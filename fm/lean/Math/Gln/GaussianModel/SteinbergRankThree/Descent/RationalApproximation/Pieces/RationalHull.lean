import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.HullComparison

namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology RankTwoForms

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {V : Variety Ω (Fin 2)} {V' : Variety Ω' (Fin 2)} (e : Change V V')
  {B : ℕ → Sys Ω} {a b : Fin 2 → ℝ} {Λ ε : ℝ}

theorem exists_fits_of_forall_fits {X : Sys Ω'} (x : X.Over V'.const V'.field) (b : V.family.Box B 1) :
    ∃ Z : ℕ → Sys Ω, (∀ q, (Z q).Over V.const V.field) ∧ ∀ {T κ a}, V.family.IsPad T κ a → V.family.Swallows T κ →
      (∀ q, V.family.Fits B (T * fun _ => Z q) κ) → V'.family.Fits (e.family.sys B) (e.family.sys T * fun _ => X) κ := by
  choose Z z C c h using fun q : ℕ => e.exists_hull_le x (Nat.one_div_pos_of_nat (n := q))
  refine ⟨Z, z, fun {T κ a} t s f ε e0 => ?_⟩
  have t' := e.family.isPad t s
  have b' := e.family.box b
  have o {Y : Sys Ω'} (y : Y.Over V'.const V'.field) m := (t'.box.even.over.mul (Variety.modest y).over).mul (b'.even.over.pow m)
  obtain l | l := le_total 1 ε
  · exact .of_forall fun m => (hullIn_le (o x m) t.unit_pos (by positivity)).trans
      ((div_le_self (sq_nonneg _) l).trans (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))
  obtain ⟨q, small⟩ := exists_nat_one_div_lt (show 0 < ε / 2 * ε by positivity)
  obtain ⟨δ, d0, d⟩ := exists_pos_mul_lt (half_pos e0) (C q + 1)
  have c := c q
  refine (e.family.fits t.box.even.over (Variety.modest (z _)).over b.even.over t.unit_pos (f q) δ d0).mono fun m few => ?_
  have L0 : 0 ≤ m ^ 2 / ε := by positivity
  have om := t'.box.even.over.mul (b'.even.over.pow m)
  have oz := o (e.over_sys (z q)) m
  have lim {Y} (y : V'.family.Over Y) := tendsto_hullIn y t.unit_pos L0
  have key := le_of_tendsto_of_tendsto ((lim (o x m)).sub (lim om)) ((((lim oz).sub (lim om)).const_mul (C q)).add_const (ε / 2 * m ^ 2)) <|
    om.mono fun n o => by
      have u := t.unit_pos n
      have := h q _ o.top _ (mul_nonneg L0 u.le)
      grw [small.le] at this
      simp only [Pi.mul_apply, mul_left_comm _ (e.family.sys T n), mul_assoc (e.family.sys T n), ← sub_div] at this ⊢
      exact (div_le_div_of_nonneg_right this u.le).trans_eq (by rw [add_div, mul_div_assoc]; congr 1; field_simp)
  have h₁ := (hullIn_mono oz t.unit_pos L0 (by gcongr; nlinarith)).trans few
  have h₂ := (t'.hullIn_box_pow b' m).symm.trans_le <| hullIn_mono om t.unit_pos (sq_nonneg (m : ℝ)) (le_div_self (sq_nonneg _) e0 l)
  have h₃ := hullIn_le_mul om (Variety.modest (e.over_sys (z q))).over t.unit_pos L0
  rw [mul_right_comm] at h₃
  linarith [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) c, mul_le_mul_of_nonneg_right d.le (sq_nonneg (m : ℝ))]

variable (V) in
structure Spare (T : ℕ → Sys Ω) (κ : ℕ → ℝ) (a : Fin 2 → ℝ) : Prop where
  pos (n) : 0 < κ n
  le {X : Sys Ω} {K : ℕ → Sys Ω} {c σ Λ : ℝ} : X.Over V.const V.field → 0 ≤ Λ →
    (∀ᶠ n in hyperfilter ℕ, (K n).IsSub V.const (T n * X) ∧ (T n * X).size - (K n).size ≤ c * κ n * (T n * X).rank) →
    Tendsto (fun n => (K n).rank / (T n * X).rank) (hyperfilter ℕ) (𝓝 σ) → V.hull X a Λ ≤ σ * V.family.hull K Λ + c

theorem exists_spare {α : Type} [Countable α] {X : α → Sys Ω'} (x : ∀ j, (X j).Over V'.const V'.field) (p : ∀ i, 0 < a i) (q : ∀ i, 0 < b i) :
    ∃ T κ, V.family.Box T (b + a) ∧ Spare V' (e.family.sys T) κ a ∧
      ∀ j Λ, 0 ≤ Λ → V'.family.hullIn (e.family.sys T * fun _ => X j) κ Λ = V'.hull (X j) (b + a) Λ := by
  obtain ⟨B, one⟩ := V.family.exists_box (a := 1) (by simp)
  obtain ⟨W, w⟩ := V.family.exists_box fun i => (p i).le
  choose Z z h using fun j => exists_fits_of_forall_fits e (x j) one
  obtain ⟨S, s, sw⟩ := exists_swallows (Over.one (𝓕 := V.family))
  obtain ⟨T, rfl, ab⟩ := exists_pad (𝓕 := V.family)
    (X := fun j : Option (α × ℕ × ℕ) => W * j.elim (1 * S) fun j => (fun _ => Z j.1 j.2.1) * B ^ j.2.2)
    (fun j => w.even.over.mul (j.rec (Over.one.mul s) fun j => (Variety.modest (z _ _)).over.mul (one.even.over.pow _))) q
  have t := T.isPad_mul w (Stable.absorbed_factors T w.even.over (Over.one.mul s) (ab none))
  simp only [← mul_assoc] at ab
  have all : V.family.Swallows (T.sys * W) T.κ := by simpa using sw t (ab none)
  have t' := e.family.isPad T.isPad (all.of_mul T.over w.even.over T.κ_pos)
  have w' := e.family.box w
  refine ⟨_, T.κ, t.box, ⟨T.κ_pos, fun {X K c σ Λ} x l k share => ?_⟩, fun j Λ l => ?_⟩
  · have eq : ∀ᶠ n in hyperfilter ℕ, e.family.sys (T.sys * W) n * X = e.family.sys T.sys n * (e.family.sys W n * X) :=
      (e.family.sys_mul T.over w.even.over).mono fun n h => by rw [h, Pi.mul_apply, mul_assoc]
    rw [← V'.hullAt_family, (Variety.modest x).hullAt_eq w' p l]
    exact t'.hull_le_sub (w'.even.over.mul (Variety.modest x).over) l ((k.and eq).mono fun n ⟨k, h⟩ => by rwa [h] at k)
      (share.congr' (eq.mono fun n h => by simp only [h]; rfl))
  · exact ((e.family.isPad t all).hullIn_eq_hullAt (e.family.box one)
      (h j t all fun q => (Variety.modest (z j q)).fits t one fun m => ab (some (j, q, m))) (Variety.modest (x j)) l).trans (V'.hullAt_family ..)

theorem eventually_hull_le {X : Sys Ω} (x : X.Over V.const V.field) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) (e0 : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), V.hull X ((fun _ => t) + a) Λ < V.hull X a Λ + ε := by
  obtain ⟨W, w⟩ := V.family.exists_box fun i => (p i).le
  have m := Variety.modest x
  obtain ⟨δ, d, h⟩ := Varieties.hull_mul_le (w.even.over.mul m.over) l (half_pos e0)
  filter_upwards [Ioo_mem_nhdsGT d] with t ⟨t0, t1⟩
  obtain ⟨T, b⟩ := V.family.exists_box (a := fun _ => t) fun _ => t0.le
  rw [← V.hullAt_family, ← V.hullAt_family, m.hullAt_eq w p l, m.hullAt_eq (b.mul w) (fun i => add_pos t0 (p i)) l, mul_assoc, mul_comm]
  exact (h T b.even.rational fun i => (congrFun b.even.deg_eq i).trans_le t1.le).trans_lt (by linarith)

theorem hull_mem {X : Sys Ω} (x : X.Over V.const V.field) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) : V.hull X a Λ ∈ Set.Icc 0 Λ := by
  obtain ⟨B, b⟩ := V.family.exists_box fun i => (p i).le
  have o := b.even.over.mul (Variety.modest x).over
  rw [← V.hullAt_family, (Variety.modest x).hullAt_eq b p l]
  exact ⟨hull_nonneg o l, price_hull_le_parameter₂ o l⟩

end SteinbergRankThree.Descent.Pieces
