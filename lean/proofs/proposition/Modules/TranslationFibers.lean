import FrozenKernel

namespace A1C9

open scoped Classical

variable {I : Type} [Fintype I] [AddCommGroup I]

/-- The translations as written in both clauses of the frozen proposition. -/
def addTranslate (g i : I) : I := i + g

theorem mem_stabilizers (a : I → ℕ) (g : I) :
    g ∈ stabilizers addTranslate a ↔ translated addTranslate g a = a := by
  classical
  simp [stabilizers]

theorem stabilizerSize_pos (a : I → ℕ) : 0 < stabilizerSize addTranslate a := by
  apply Finset.card_pos.mpr
  refine ⟨0, (mem_stabilizers a 0).2 ?_⟩
  funext i
  simp [translated, addTranslate]

omit [Fintype I] in
theorem translate_eq_iff (a : I → ℕ) (x r : I) :
    translated addTranslate x a = translated addTranslate r a ↔
      translated addTranslate (x - r) a = a := by
  constructor
  · intro h
    funext i
    have hi := congrFun h (i - r)
    change a ((i - r) + x) = a ((i - r) + r) at hi
    change a (i + (x - r)) = a i
    have h₁ : (i - r) + x = i + (x - r) := by abel
    rwa [h₁, sub_add_cancel] at hi
  · intro h
    funext i
    have hi := congrFun h (i + r)
    change a ((i + r) + (x - r)) = a (i + r) at hi
    change a (i + x) = a (i + r)
    have h₁ : (i + r) + (x - r) = i + x := by abel
    rwa [h₁] at hi

omit [Fintype I] in
private theorem translate_add_sub (r g : I) : (r + g) - r = g := by
  abel

/-- All fibers of translation on words are translates of the original stabilizer. -/
theorem translation_fiber_eq_image (a : I → ℕ) (r : I) :
    (Finset.univ.filter fun x =>
      translated addTranslate x a = translated addTranslate r a) =
      (stabilizers addTranslate a).image (r + ·) := by
  classical
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro hx
    refine ⟨x - r, (mem_stabilizers a _).2 ((translate_eq_iff a x r).1 hx), ?_⟩
    abel
  · rintro ⟨g, hg, rfl⟩
    apply (translate_eq_iff a (r + g) r).2
    rw [translate_add_sub]
    exact (mem_stabilizers a g).1 hg

theorem translate_preserves_nonzero (a : I → ℕ) {g : I}
    (hg : g ∈ stabilizers addTranslate a) (i : I) :
    a (i + g) ≠ 0 ↔ a i ≠ 0 := by
  have hi : a (i + g) = a i := congrFun ((mem_stabilizers a g).1 hg) i
  rw [hi]

/-- Word translates have a common fiber size, also on any invariant subset of sites. -/
theorem stabilizerSize_dvd_card (a : I → ℕ) (sites : Finset I)
    (hsites : ∀ r ∈ sites, ∀ g ∈ stabilizers addTranslate a, r + g ∈ sites) :
    stabilizerSize addTranslate a ∣ sites.card := by
  classical
  let f := fun r : I => translated addTranslate r a
  have hfiber (v : I → ℕ) (hv : v ∈ sites.image f) :
      (sites.filter fun x => f x = v).card = stabilizerSize addTranslate a := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    have hset : (sites.filter fun x => f x = f r) =
        (stabilizers addTranslate a).image (r + ·) := by
      ext x
      constructor
      · intro hx
        have hx' : x ∈ Finset.univ.filter (fun y =>
            translated addTranslate y a = translated addTranslate r a) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
        rw [translation_fiber_eq_image a r] at hx'
        exact hx'
      · intro hx
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
        apply Finset.mem_filter.mpr
        refine ⟨hsites r hr g hg, ?_⟩
        change translated addTranslate (r + g) a = translated addTranslate r a
        apply (translate_eq_iff a (r + g) r).2
        rw [translate_add_sub]
        exact (mem_stabilizers a g).1 hg
    simp only [hset, Finset.card_image_of_injective _ (add_right_injective r), stabilizerSize]
  refine ⟨(sites.image f).card, ?_⟩
  calc
    sites.card = ∑ v ∈ sites.image f, (sites.filter fun x => f x = v).card :=
      Finset.card_eq_sum_card_image f sites
    _ = ∑ _v ∈ sites.image f, stabilizerSize addTranslate a :=
      Finset.sum_congr rfl hfiber
    _ = stabilizerSize addTranslate a * (sites.image f).card := by
      simp [Nat.mul_comm]

theorem stabilizerSize_dvd_card_univ (a : I → ℕ) :
    stabilizerSize addTranslate a ∣ Fintype.card I := by
  simpa only [Finset.card_univ] using
    stabilizerSize_dvd_card a Finset.univ (fun r _ g _ => Finset.mem_univ (r + g))

theorem stabilizerSize_dvd_errorCount (a : I → ℕ) :
    stabilizerSize addTranslate a ∣ errorCount a := by
  apply stabilizerSize_dvd_card a (errorSupport a)
  intro r hr g hg
  simp only [errorSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  exact (translate_preserves_nonzero a hg r).2 hr

theorem stabilizerSize_dvd_gcd (a : I → ℕ) :
    stabilizerSize addTranslate a ∣ Nat.gcd (errorCount a) (Fintype.card I) :=
  Nat.dvd_gcd (stabilizerSize_dvd_errorCount a) (stabilizerSize_dvd_card_univ a)

noncomputable def orbitWords (a : I → ℕ) : Finset (I → ℕ) := by
  classical
  exact Finset.univ.image fun r => translated addTranslate r a

theorem orbitWords_nonempty (a : I → ℕ) : (orbitWords a).Nonempty := by
  classical
  unfold orbitWords
  exact ⟨translated addTranslate (0 : I) a, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

theorem orbitSum_eq_card_mul_sum (a : I → ℕ) :
    orbitSum addTranslate a =
      (stabilizerSize addTranslate a : ℚ) * (orbitWords a).sum (kernel a) := by
  classical
  let f := fun r : I => translated addTranslate r a
  have hmap : ∀ x ∈ (Finset.univ : Finset I), f x ∈ orbitWords a := by
    intro x hx
    unfold orbitWords
    exact Finset.mem_image_of_mem _ hx
  change (Finset.univ.sum fun x => kernel a (f x)) = _
  rw [← Finset.sum_fiberwise_of_maps_to' hmap (kernel a)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  unfold orbitWords at hv
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
  change (Finset.univ.filter fun x =>
    translated addTranslate x a = translated addTranslate r a).sum
      (fun _ => kernel a (translated addTranslate r a)) = _
  simp only [translation_fiber_eq_image a r, Finset.sum_const,
    Finset.card_image_of_injective _ (add_right_injective r), nsmul_eq_mul, stabilizerSize]

theorem symmetrizedRate_eq_sum_orbitWords (a : I → ℕ) :
    symmetrizedRate addTranslate a = (orbitWords a).sum (kernel a) := by
  have hn : (stabilizerSize addTranslate a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (stabilizerSize_pos a))
  rw [symmetrizedRate, orbitSum_eq_card_mul_sum, mul_comm, mul_div_cancel_right₀ _ hn]

end A1C9
