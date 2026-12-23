import UniformPoissonConsumer
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- The zero and one coefficients of a real generating function. Multiplication
keeps only degrees zero and one. Signed coefficients are allowed. -/
structure OneCount where
  zero : ℝ
  one : ℝ
  deriving Inhabited

noncomputable def OneCount.conv (a b : OneCount) : OneCount :=
  ⟨a.zero*b.zero, a.one*b.zero+a.zero*b.one⟩

noncomputable def OneCount.unit : OneCount := ⟨1,0⟩

noncomputable instance : CommMonoid OneCount where
  mul := OneCount.conv
  one := OneCount.unit
  mul_assoc a b c := by
    cases a
    cases b
    cases c
    change OneCount.conv (OneCount.conv _ _) _ = OneCount.conv _ (OneCount.conv _ _)
    simp only [OneCount.conv]
    congr 1 <;> ring
  one_mul a := by
    change OneCount.conv OneCount.unit a = a
    cases a
    simp [OneCount.conv, OneCount.unit]
  mul_one a := by
    change OneCount.conv a OneCount.unit = a
    cases a
    simp [OneCount.conv, OneCount.unit]
  mul_comm a b := by
    change OneCount.conv a b = OneCount.conv b a
    cases a
    cases b
    simp only [OneCount.conv]
    congr 1 <;> ring

@[simp] theorem oneCount_zero_mul (x y : OneCount) : (x*y).zero = x.zero*y.zero := rfl
@[simp] theorem oneCount_one_mul (x y : OneCount) :
    (x*y).one = x.one*y.zero + x.zero*y.one := rfl
@[simp] theorem oneCount_zero_one : (1 : OneCount).zero = 1 := rfl
@[simp] theorem oneCount_one_one : (1 : OneCount).one = 0 := rfl

noncomputable def bernOneCount (b : ℝ) : OneCount := ⟨1-b,b⟩

noncomputable def geomOneCount (a : ℝ) : OneCount :=
  ⟨1/(1+a), a/(1+a)^2⟩

noncomputable def countFactor {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (a : ι → ℝ) (i : ι) : OneCount :=
  if i ∈ B then bernOneCount (a i) else geomOneCount (a i)

theorem count_zero_prod {ι : Type*} (s : Finset ι) (f : ι → OneCount) :
    (∏ i ∈ s, f i).zero = ∏ i ∈ s, (f i).zero := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.prod_insert hi, ih]

/-- A uniform bound on the one coefficient and its odds, plus the union
bound for the zero coefficient. These are stable under convolution. -/
theorem count_bounds {ι : Type*} (s : Finset ι) (f : ι → OneCount) (a : ι → ℝ)
    {κ : ℝ} (_hκ : 0 ≤ κ)
    (ha : ∀ i ∈ s, 0 ≤ a i)
    (h0 : ∀ i ∈ s, 0 ≤ (f i).zero)
    (h1 : ∀ i ∈ s, (f i).zero ≤ 1)
    (hu : ∀ i ∈ s, 1-a i ≤ (f i).zero)
    (hp : ∀ i ∈ s, 0 ≤ (f i).one)
    (hm : ∀ i ∈ s, (f i).one ≤ a i)
    (ho : ∀ i ∈ s, (f i).one ≤ κ*a i*(f i).zero) :
    let F := ∏ i ∈ s, f i
    let T := ∑ i ∈ s, a i
    0 ≤ F.zero ∧ F.zero ≤ 1 ∧ 1-T ≤ F.zero ∧
      0 ≤ F.one ∧ F.one ≤ T ∧ F.one ≤ κ*T*F.zero := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have him : i ∈ insert i s := Finset.mem_insert_self _ _
    have hs (j : ι) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    obtain ⟨z0,z1,zu,o0,om,oo⟩ := ih (fun j hj => ha j (hs j hj))
      (fun j hj => h0 j (hs j hj)) (fun j hj => h1 j (hs j hj))
      (fun j hj => hu j (hs j hj)) (fun j hj => hp j (hs j hj))
      (fun j hj => hm j (hs j hj)) (fun j hj => ho j (hs j hj))
    have A := ha i him
    have Z0 := h0 i him
    have Z1 := h1 i him
    have ZU := hu i him
    have O0 := hp i him
    have OM := hm i him
    have OO := ho i him
    dsimp only
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [oneCount_zero_mul, oneCount_one_mul]
    refine ⟨mul_nonneg Z0 z0, ((mul_le_of_le_one_left z0 Z1).trans z1), ?_,
      add_nonneg (mul_nonneg O0 z0) (mul_nonneg Z0 o0), ?_, ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr Z1) (sub_nonneg.mpr z1)]
    · exact add_le_add ((mul_le_of_le_one_right O0 z1).trans OM)
        ((mul_le_of_le_one_left o0 Z1).trans om)
    · have hL := mul_le_mul_of_nonneg_right OO z0
      have hR := mul_le_mul_of_nonneg_left oo Z0
      nlinarith only [hL, hR]

theorem bernOneCount_sub_geomOneCount (b : ℝ) (T : OneCount) (hb : 0 ≤ b) :
    (bernOneCount b*T).one - (geomOneCount b*T).one =
      b^2 / (1+b)^2 * ((2+b)*T.zero - (1+b)*T.one) := by
  have h : 0 < 1+b := by linarith
  simp only [oneCount_one_mul, bernOneCount, geomOneCount]
  field_simp [h.ne']
  ring

/-- A failed conversion forces both a large leading Bernoulli and an explicit
lower bound in terms of the background zero probability. -/
theorem bernOneCount_failure {b r : ℝ} (T : OneCount)
    (hb0 : 0 ≤ b) (hb1 : b < 1) (hr : r ≤ 3/2)
    (hT : 0 < T.zero) (hodds : (1-b)*T.one ≤ (r-b)*T.zero)
    (hfail : (bernOneCount b*T).one < (geomOneCount b*T).one) :
    1/3 < b ∧ 2*T.zero/(1+b) < (bernOneCount b*T).one := by
  have hden : 0 < 1+b := by linarith
  have hk : (2+b)*T.zero < (1+b)*T.one := by
    have hh : b^2/(1+b)^2*((2+b)*T.zero-(1+b)*T.one) < 0 := by
      rw [← bernOneCount_sub_geomOneCount b T hb0]
      exact sub_neg.mpr hfail
    exact sub_neg.mp (neg_of_mul_neg_right hh (by positivity))
  have hrt : 2 < r*(1+b) := by
    have hL := mul_lt_mul_of_pos_left hk (sub_pos.mpr hb1)
    have hR := mul_le_mul_of_nonneg_left hodds hden.le
    have hh : 0 < (r*(1+b)-2)*T.zero := by nlinarith only [hL,hR]
    exact sub_pos.mp (pos_of_mul_pos_left hh hT.le)
  constructor
  · have h := mul_le_mul_of_nonneg_right hr hden.le
    linarith
  · apply (div_lt_iff₀ hden).mpr
    have hL := mul_lt_mul_of_pos_left hk (sub_pos.mpr hb1)
    simp only [oneCount_one_mul, bernOneCount]
    nlinarith only [hL]

private theorem geomMerge_poly {t d : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 3/2)
    (hd' : d ≤ t^2/4) :
    (3/2-t)*(1+t+d)+d ≤ 5/3 := by
  have h := mul_le_mul_of_nonneg_left hd' (show 0 ≤ (5/2:ℝ)-t by linarith)
  nlinarith only [h, sq_nonneg (t-2/3), mul_nonneg ht (sq_nonneg t)]


theorem geomOneCount_merge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : a+b ≤ 3/2) (T : OneCount) (h0 : 0 ≤ T.zero)
    (hodds : T.one ≤ (3/2-(a+b))*T.zero) :
    (geomOneCount (a+b)*T).one ≤ ((geomOneCount a*geomOneCount b)*T).one := by
  let t := a+b
  let d := a*b
  have ht0 : 0 ≤ t := add_nonneg ha hb
  have hd0 : 0 ≤ d := mul_nonneg ha hb
  have hd : d ≤ t^2/4 := by dsimp [t,d]; nlinarith [sq_nonneg (a-b)]
  have hu : 0 < 1+t := by linarith
  have hv : 0 < 1+t+d := by linarith
  have hp := geomMerge_poly ht0 ht hd
  have hratio : 3/2-t ≤ (2*(1+t)-t*d)/((1+t)*(1+t+d)) := by
    calc
      _ ≤ (2-d)/(1+t+d) := (le_div_iff₀ hv).mpr (by linarith only [hp])
      _ ≤ _ := by
        have h : (2-d)/(1+t+d) * ((1+t)*(1+t+d)) = (2-d)*(1+t) := by
          field_simp [hv.ne']
        apply (le_div_iff₀ (mul_pos hu hv)).mpr
        rw [h]
        nlinarith
  have hbr : 0 ≤ ((2*(1+t)-t*d)/((1+t)*(1+t+d)))*T.zero - T.one :=
    sub_nonneg.mpr (hodds.trans (mul_le_mul_of_nonneg_right hratio h0))
  apply sub_nonneg.mp
  calc
    _ = (d/((1+t)*(1+t+d))) *
        (((2*(1+t)-t*d)/((1+t)*(1+t+d)))*T.zero-T.one) := by
      simp only [oneCount_one_mul, oneCount_zero_mul, geomOneCount]
      have h : 1+t+d = (1+a)*(1+b) := by dsimp [t,d]; ring
      rw [h]
      dsimp [t,d]
      field_simp [show 0 < 1+a by linarith, show 0 < 1+b by linarith,
        show 0 < 1+(a+b) by linarith]
      ring
    _ ≥ 0 := mul_nonneg (div_nonneg hd0 (mul_pos hu hv).le) hbr

theorem geomOneCount_one_le_quarter {r : ℝ} (hr : 0 ≤ r) :
    (geomOneCount r).one ≤ 1/4 := by
  change r/(1+r)^2 ≤ 1/4
  exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (r-1)])

/-- A difference formula whose coefficients remain well-conditioned throughout
the central Poisson window. -/
theorem geomOneCount_pair_surplus {r v : ℝ} (hr : 0 ≤ r) (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    let d := r^2*v*(1-v)
    r * ((geomOneCount (r*v) * geomOneCount (r*(1-v))).one -
      (geomOneCount r).one) =
      v*(1-v)*(r/(1+r))^3*(2-r*d/(1+r))/(1+d/(1+r))^2 := by
  dsimp only
  have h₁ : 0 < 1+r := by linarith
  have hm : 0 ≤ r*v := mul_nonneg hr hv
  have hn : 0 ≤ r*(1-v) := mul_nonneg hr (sub_nonneg.mpr hv1)
  have h₂ : 0 < 1+r*v := by linarith
  have h₃ : 0 < 1+r*(1-v) := by linarith
  have h₄ : 0 < 1+r^2*v*(1-v)/(1+r) := by positivity
  simp only [oneCount_one_mul, geomOneCount]
  field_simp [h₁.ne', h₂.ne', h₃.ne', h₄.ne']
  ring

theorem geomOneCount_pair_central {r v : ℝ}
    (hr0 : 64/81 ≤ r) (hr1 : r ≤ 4/3) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v*(1-v)/10 ≤ r * ((geomOneCount (r*v)*geomOneCount (r*(1-v))).one -
      (geomOneCount r).one) := by
  have hr : 0 ≤ r := by linarith
  have hden : 0 < 1+r := by linarith
  let d := r^2*v*(1-v)
  have hv : 0 ≤ v*(1-v) := mul_nonneg hv0 (sub_nonneg.mpr hv1)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd1 : d ≤ r^2/4 := by
    have h := mul_le_mul_of_nonneg_left (show v*(1-v) ≤ 1/4 by
      nlinarith [sq_nonneg (v-1/2)]) (sq_nonneg r)
    dsimp [d]
    nlinarith only [h]
  have hquot : r/(1+r) ≤ 4/7 := (div_le_iff₀ hden).mpr (by linarith)
  have ha : d/(1+r) ≤ 4/21 := by
    have hh := div_le_div_of_nonneg_right hd1 hden.le
    have hprod := mul_le_mul hquot hr1 hr (by norm_num : (0:ℝ) ≤ 4/7)
    nlinarith only [hh, hprod, show r^2/4/(1+r) = (r/(1+r))*r/4 by ring]
  have hb : r*d/(1+r) ≤ 16/63 := by
    have h := mul_le_mul hr1 ha (div_nonneg hd hden.le) (by norm_num : (0:ℝ) ≤ 4/3)
    rw [← mul_div_assoc] at h
    norm_num at h ⊢
    exact h
  have hc : (11/25 : ℝ) ≤ r/(1+r) := (le_div_iff₀ hden).mpr (by linarith)
  have hf : (11/25 : ℝ)^3*(17/10) ≤ (r/(1+r))^3*(2-r*d/(1+r)) :=
    mul_le_mul (pow_le_pow_left₀ (by norm_num) hc _) (by linarith)
      (by norm_num) (by positivity)
  have hg : (1+d/(1+r))^2 ≤ (6/5 : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hcomp : (1/10 : ℝ) ≤ (r/(1+r))^3*(2-r*d/(1+r))/(1+d/(1+r))^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hf,hg]
  have he := geomOneCount_pair_surplus hr hv0 hv1
  change _ = v*(1-v)*(r/(1+r))^3*(2-r*d/(1+r))/(1+d/(1+r))^2 at he
  rw [he]
  have h := mul_le_mul_of_nonneg_left hcomp hv
  convert h using 1 <;> ring

end A1C9.VirtualCharacter
