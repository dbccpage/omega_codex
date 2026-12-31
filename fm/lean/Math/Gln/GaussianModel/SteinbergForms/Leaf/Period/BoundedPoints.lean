import Gln.GaussianModel.SteinbergForms.Leaf.Period.PluckerCoordinates

noncomputable section
namespace SteinbergForms.Leaf.Shtuka
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity fn)
open Matrix Finset Filter Function
open scoped MatrixGroups NNReal Topology
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {n : ℕ} [NeZero n] {S : Type} {𝒰 : Ultrafilter S}

structure Balanced (z : Shtuka K n) : Prop where
  le (i j) : (z.entry i j).height ≤ 1
  ge {v} : (∀ j, (z.site v j).height ≤ 1) → ‖v‖₊ ≤ 2

omit [NeZero n] in
theorem entry_update (z : Shtuka K n) (k v) : (updateRow (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) k v • z).entry = update z.entry k (z.site v) := by
  ext i j : 2; obtain rfl | e := eq_or_ne i k <;> simp [entry_smul, site_apply, one_apply, *]
omit [NeZero n] in
theorem det_update (k v) : (updateRow (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) k v).det = v k := by simp [← cramer_transpose_apply]

theorem exists_balanced {z : Shtuka K n} (o : z.base ≠ 0) : ∃ a : Matrix (Fin n) (Fin n) ℚ_[ℓ], (a • z).Balanced := by
  let A := {a : Matrix (Fin n) (Fin n) ℚ_[ℓ] // ∀ i j, ((a • z).entry i j).height ≤ 1}
  have b : BddAbove (Set.range fun a : A => (a.1 • z).base.height) := ⟨_, Set.forall_mem_range.2 fun a => height_base_le a.2⟩
  obtain ⟨C, p, l⟩ := Roots.exists_height_le K (r := ‖z.entry‖) (by simp [pi_norm_lt_iff, Roots.norm_lt_one])
  obtain ⟨c, q, k⟩ := NormedField.exists_nnnorm_lt ℚ_[ℓ] (inv_pos.2 p)
  let a : A := ⟨c • 1, fun i j => by
    simpa [entry_smul, site_apply, one_apply, Roots.height_smul, p.ne'] using mul_le_mul' k.le (l _ (z.norm_entry_le i j))⟩
  have : Nonempty A := ⟨a⟩
  obtain ⟨a, h⟩ := exists_lt_of_lt_ciSup <| half_lt_self <| lt_of_lt_of_le (pos_iff_ne_zero.2 (by simp [a, base_smul, o, nnnorm_pos.1 q])) (le_ciSup b a)
  refine ⟨a, a.2, fun {v} l => pi_nnnorm_le_iff.2 fun k => le_of_mul_le_mul_right ?_ h.pos⟩
  have := le_ciSup b ⟨updateRow 1 k v * a, fun i j => by rw [mul_smul, entry_update]; obtain rfl | e := eq_or_ne i k <;> simp [a.2, *]⟩
  dsimp only at this; rw [mul_smul, base_smul, det_update, Roots.height_smul] at this
  exact this.trans ((div_le_iff₀' two_pos).1 h.le)

omit [NeZero n] in
theorem Balanced.det_ne {z : Shtuka K n} {a : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : (a • z).Balanced) : a.det ≠ 0 := fun e => by
  obtain ⟨v, p, e⟩ := exists_vecMul_eq_zero_iff.2 e
  obtain ⟨d, l⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] (2 / ‖v‖₊)
  rw [div_lt_iff₀ (nnnorm_pos.2 p), ← nnnorm_smul] at l
  exact l.not_ge (h.ge fun j => by simp [site_smul, e])

namespace Exchange
variable {z : S → Shtuka K n} {I : Finset (Fin n)} {h : Fin n → Both n}

def vol (z : S → Shtuka K n) (h : Fin n → Both n) (s : S) := ((z s).mix h).base
def swaps (z : S → Shtuka K n) (h : Fin n → Both n) (i : Fin n) : Both n →ₗ[ℚ_[ℓ]] S → Roots ℂ_[ℓ] := .pi fun s => (z s).swap h i
@[simp] theorem swaps_apply (i x s) : swaps z h i x s = (z s).swap h i x := rfl
theorem swaps_self (i) : swaps z h i (h i) = vol z h := funext fun _ => swap_self ..

theorem bdd (b : ∀ s, (z s).Balanced) (h) : Bdd (vol z h) := ⟨_, fun s => height_base_le fun i => height_row_le (b s).le (h i)⟩

variable (𝒰 z I h) in
structure Good : Prop where
  site : ∀ i ∈ I, (h i).2 = 0
  torsion : ∀ i ∉ I, (h i).1 = 0
  big : vol z h ∉ small 𝒰 ℂ_[ℓ]

theorem Good.update (g : Good 𝒰 z I h) {i v} (k : swaps z h i (v, 0) ∉ small 𝒰 ℂ_[ℓ]) : Good 𝒰 z (insert i I) (update h i (v, 0)) :=
  ⟨fun j _ => by have := g.site j; grind, fun j _ => by have := g.torsion j; grind, k⟩

theorem Good.second (g : Good 𝒰 z I h) {y} (t : Tame 𝒰 y) (f : ∀ s, log (y s) ≠ 0) {Q : S → Fin n → Curve}
    (q : ∀ s j, (y s).leg (Q s j) ≤ 1) (k : ∀ s v, (y s).leg (∑ j, fn ((z s).site v j) * Q s j) = 0) {u : Fin n → ℚ_[ℓ]}
    (A : ∀ i ∉ I, swaps z h i (0, u) ∈ small 𝒰 ℂ_[ℓ]) : Null 𝒰 fun s => (y s).leg (fn (vol z h s)) * (y s).leg (∑ j, u j • Q s j) := by
  have R (s x) : ∑ j, fn ((z s).row x j) * Q s j = ∑ j, fn ((z s).site x.1 j) * Q s j + elementT * ∑ j, x.2 j • Q s j := by
    simp [row_apply, add_mul, sum_add_distrib, Roots.fn_unity, mul_sum]
  have N (i j) : (h i).2 j • swaps z h i (0, u) ∈ small 𝒰 ℂ_[ℓ] := by
    by_cases m : i ∈ I; exacts [by simp [g.site i m], Submodule.smul_mem _ _ (A i m)]
  have N (i j) := (t.leg_null (N i j)).mul ⟨1, .of_forall (q · j)⟩
  simp only [← Valuation.map_mul] at N
  refine (Null.sum (t := univ) fun i => .sum (t := univ) (N i)).mono fun s => (mul_left_cancel₀ (Roots.leg_tElement_ne_zero (f s)) ?_).le
  have e : fn (vol z h s) * ∑ j, fn ((z s).row (0, u) j) * Q s j = ∑ i, fn ((z s).swap h i (0, u)) * ∑ j, fn ((z s).row (h i) j) * Q s j := by
    simp only [mul_sum, ← mul_assoc, vol, (z s).cramer_swap h (0, u), sum_mul]; exact sum_comm
  simp only [R, map_zero, Pi.zero_apply, zero_mul, sum_const_zero, zero_add, mul_add, sum_add_distrib, mul_left_comm _ elementT] at e
  simp only [← Valuation.map_mul]
  rw [e, add_comm, Valuation.map_add_supp _ _ (Ideal.sum_mem _ fun i _ => by rw [Valuation.mem_supp_iff, map_mul, k, mul_zero])]
  simp only [mul_sum, Pi.smul_apply, swaps_apply, map_smul, smul_mul_assoc, mul_smul_comm]

variable (b : ∀ s, (z s).Balanced) (M : Maximal (∃ h, Good 𝒰 z · h) I)
include M

theorem Good.small (g : Good 𝒰 z I h) {i} (m : i ∉ I) (v) : swaps z h i (v, 0) ∈ small 𝒰 ℂ_[ℓ] :=
  by_contra fun k => m (M.2 ⟨_, g.update k⟩ (subset_insert ..) (mem_insert_self ..))

include b
theorem Good.exists_indep (g : Good 𝒰 z I h) (u : I ≠ univ) : ∃ i ∈ I, ∃ v, ∀ c : ℚ_[ℓ], swaps z h i (v, 0) - c • vol z h ∉ Leaf.small 𝒰 ℂ_[ℓ] := by
  by_contra! H
  have this (v) : v ∈ Submodule.span ℚ_[ℓ] (Set.range fun i : I => (h i).1) := by
    have this (i) : ∃ c : ℚ_[ℓ], (i ∉ I → c = 0) ∧ swaps z h i (v, 0) - c • vol z h ∈ Leaf.small 𝒰 ℂ_[ℓ] := by
      by_cases m : i ∈ I; exacts [by simpa [m] using H i m v, ⟨0, by simpa using g.small M m v⟩]
    choose c o k using this
    have e : (v, 0) - ∑ i, c i • h i = (v - ∑ i, c i • (h i).1, 0) := Prod.ext (by simp [Prod.fst_sum]) <| by
      simpa [Prod.snd_sum] using sum_eq_zero fun i _ => by by_cases m : i ∈ I <;> simp [g.site, o, m]
    have N (j) : (fun s => (z s).site (v - ∑ i, c i • (h i).1) j) ∈ Leaf.small 𝒰 K := Null.cancel (k := g.big) <| by
      refine (Null.sum (v := fun _ => gauss 1) (t := univ) (f := fun i s => fn ((swaps z h i (v, 0) - c i • vol z h) s) * fn ((z s).row (h i) j)) fun i => ?_).mono fun s => ?_
      · simp only [map_mul]; exact Null.mul (k i) ⟨_, .of_forall fun s => height_row_le (b s).le ..⟩
      beta_reduce; rw [show (z s).site (v - ∑ i, c i • (h i).1) j = (z s).row ((v, 0) - ∑ i, c i • h i) j by rw [e, row_apply]; simp, Roots.height, Roots.height, ← map_mul]
      refine (congrArg _ ?_).le
      simp [mul_sub, sub_mul, vol, mul_sum, (z s).cramer_swap h (v, 0)]
    have E : v - ∑ i, c i • (h i).1 = 0 := by
      generalize v - _ = w at N; by_contra p
      obtain ⟨d, l⟩ := NormedField.exists_lt_nnnorm ℚ_[ℓ] (2 / ‖w‖₊)
      obtain ⟨s, k⟩ := (eventually_all.2 fun j => null_iff.1 (Submodule.smul_mem _ d (N j)) 1 one_pos).exists
      rw [div_lt_iff₀ (nnnorm_pos.2 p), ← nnnorm_smul] at l
      exact l.not_ge ((b s).ge fun j => by simpa using (k j).le)
    rw [sub_eq_zero.1 E]; refine sum_mem fun i _ => ?_
    by_cases m : i ∈ I; exacts [Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, m⟩, rfl⟩), by simp [o i m]]
  exact ((card_lt_iff_ne_univ I).2 u).not_ge (by simpa using finrank_le_of_span_eq_top (Submodule.eq_top_iff'.2 this))

theorem exists_good (u : I ≠ univ) (x y : S → Roots ℂ_[ℓ]) :
    ∃ h, Good 𝒰 z I h ∧ (∀ c : ℚ_[ℓ], vol z h - c • x ∉ small 𝒰 ℂ_[ℓ]) ∧ ∀ c : ℚ_[ℓ], vol z h - c • y ∉ small 𝒰 ℂ_[ℓ] := by
  obtain ⟨h, g⟩ := M.1
  obtain ⟨i, m, v, k⟩ := g.exists_indep b M u
  let L (x : S → Roots ℂ_[ℓ]) := ((ℚ_[ℓ] ∙ (small 𝒰 ℂ_[ℓ]).mkQ x).comap ((small 𝒰 ℂ_[ℓ]).mkQ ∘ₗ swaps z h i ∘ₗ .inl ..))
  have l (x w) : w ∈ L x ↔ ∃ c : ℚ_[ℓ], swaps z h i (w, 0) - c • x ∈ small 𝒰 ℂ_[ℓ] :=
    Submodule.mem_span_singleton.trans (exists_congr fun c => eq_comm.trans (Submodule.Quotient.eq _))
  have p (x) : ∃ w, w ∉ L x := by
    by_contra! H
    obtain ⟨⟨c, p⟩, d, q⟩ := And.intro ((l ..).1 (H v)) ((l ..).1 (H (h i).1))
    rw [← g.site i m, swaps_self] at q
    have : d ≠ 0 := fun e => g.big (by simpa [e] using q)
    exact k (c / d) (by simpa [smul_sub, smul_smul, this] using sub_mem p (Submodule.smul_mem _ (c / d) q))
  obtain ⟨w, p, q⟩ : ∃ w, w ∉ L x ∧ w ∉ L y := by
    obtain ⟨⟨v, p⟩, w, q⟩ := And.intro (p x) (p y)
    by_contra! H
    exact q (((L y).add_mem_iff_right (H v p)).1 (H _ (mt ((L x).add_mem_iff_left (not_not.1 (mt (H w) q))).1 p)))
  rw [l, not_exists] at p q
  exact ⟨_, insert_eq_of_mem m ▸ g.update (by simpa using p 0), p, q⟩

omit M in
theorem null_leg_of_orthogonal_null (o : (fun s => (z s).base) ∈ small 𝒰 ℂ_[ℓ]) {y} (t : Tame 𝒰 y) (f : ∀ s, log (y s) ≠ 0) {Q : S → Fin n → Curve}
    (q : ∀ s j, (y s).leg (Q s j) ≤ 1) (k : ∀ s v, (y s).leg (∑ j, fn ((z s).site v j) * Q s j) = 0)
    {u : Fin n → ℚ_[ℓ]} (U : ∀ l, Null 𝒰 (fun s => (z s).first l) → u ⬝ᵥ l = 0) : Null 𝒰 fun s => (y s).leg (∑ j, u j • Q s j) := by
  obtain ⟨I, -, M⟩ := Finite.exists_le_maximal (p := fun I => ∃ h, Good 𝒰 z I h) (a := ∅) ⟨fun i => (0, (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) i), by simp, by simp, by
    convert (Tame.const (𝒰 := 𝒰) Roots.unity_ne).big with s
    rw [vol, show (z s).mix _ = torsion K 1 by ext : 3; simp [mix, torsion, row_apply]]; simp⟩
  have p : I ≠ univ := by
    rintro rfl; obtain ⟨h, g⟩ := M.1
    apply g.big; convert Submodule.smul_mem _ (of fun i => (h i).1).det o; ext1 s
    rw [vol, Pi.smul_apply, ← base_smul]; congr 1; ext : 3; simp [mix, row_apply, g.site, entry_smul]; rfl
  obtain ⟨h, g, e, y'⟩ := exists_good b M p (fun _ => unity) y
  have T : Tame 𝒰 (vol z h) := ⟨bdd b h, g.big⟩
  have E : ¬Null 𝒰 fun s => ‖log (vol z h s)‖₊ := fun k => not_exists.2 e ((Tame.const Roots.unity_ne).exists_smul T.1 (by simpa [Roots.leg_unity]))
  have O : ∀ᶠ s in 𝒰, log (vol z h s) ≠ 0 := let ⟨c, p, k⟩ := not_null.1 E; k.mono fun s k => nnnorm_pos.1 (p.trans_le k)
  obtain ⟨i₀, -, v, V⟩ := g.exists_indep b M p
  have A (i) (m : i ∉ I) : swaps z h i (0, u) ∈ small 𝒰 ℂ_[ℓ] := by
    have this (x) : ∃ c : ℚ_[ℓ], swaps z h i x - c • vol z h ∈ small 𝒰 ℂ_[ℓ] := T.exists_smul (bdd b _) <|
      (((T.leg_null (g.small M m v)).mul (T.leg_bdd (bdd b (update h i₀ x)))).mono' (O.mono fun s o => ((z s).leg_swap h o i₀ i (v, 0) x).le)).cancel
        fun k => not_exists.2 V (T.exists_smul (bdd b _) k)
    choose l L using fun j => this (0, Pi.single j 1)
    have := U l <| Null.cancel (k := E) <| by
      refine (Null.sum (v := fun _ => NormedField.valuation) (t := univ)
        (f := fun j s => toC ((z s).period j) * log ((swaps z h i (0, Pi.single j 1) - l j • vol z h) s)) fun j => Null.mono (L j) fun s => ?_).mono' (O.mono fun s o => ?_)
      · rw [map_mul]; exact mul_le_of_le_one_of_le ((norm_toC _).trans_le ((z s).nnnorm_period_le j)) (Roots.nnnorm_log_le _)
      rw [first, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, ← norm_toC (K := K), ← norm_mul]
      rw [mul_comm, map_sum, sum_mul]; simp [mul_sub, (z s).log_swap h o]
    convert sum_mem (t := univ) fun j _ => Submodule.smul_mem _ (u j) (L j)
    simp only [smul_sub, sum_sub_distrib, smul_smul, ← sum_smul, ← map_smul, ← map_sum]
    rw [← dotProduct, this, zero_smul, sub_zero]; congr 1; ext <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  exact (g.second t f q k A).cancel fun k => not_exists.2 y' (t.exists_smul T.1 k)

end Exchange

theorem IsDual.site {z : Shtuka K n} {Q} (h : z.IsDual Q) (v) : z.base.leg (∑ j, fn (z.site v j) * Q j) = 0 := by
  have := Roots.leg_mulVec (v := z.mat *ᵥ Q) h.kills ((algebraMap ℚ_[ℓ] Curve).mapMatrix (of fun _ => v)) 0
  rwa [mulVec_mulVec, ← mat_smul] at this

theorem bounded_of_limit {z : S → Shtuka K n} (o : ∀ s, log (z s).base ≠ 0) (t : Tame 𝒰 fun s => (z s).base) {u}
    (U : ∀ l, Null 𝒰 (fun s => (z s).first l) → u ⬝ᵥ l = 0) (N : ¬Null 𝒰 fun s => (z s).second u) :
    ∃ r < 1, ∀ᶠ s in 𝒰, ∃ γ : SL(n, ℚ_[ℓ]), ‖(γ • z s).entry‖ ≤ r := by
  choose a b using fun s => exists_balanced (Roots.ne_of_log (o s))
  choose Q d using fun s => exists_isDual (o s)
  obtain ⟨c, p, k⟩ := (not_null (𝒰 := 𝒰) (f := fun s => ‖(a s).det‖₊)).1 fun k => N <| by
    simp only [(d _).second]
    refine Exchange.null_leg_of_orthogonal_null b ((k.mul (t.1.imp fun _ => .of_forall)).mono fun s => ?_) t o (fun s => (d s).le) (fun s v => ?_) fun l h => U l ?_
    exacts [by simp [base_smul, Roots.height_smul], by rw [site_smul, (d s).site], by simpa only [first, period_smul _ (b _).det_ne] using h]
  obtain ⟨r, l, h⟩ := Roots.exists_norm_le K (max 1 c⁻¹)
  refine ⟨r, l, k.mono fun s k => ⟨⟨updateRow 1 0 (Pi.single 0 (a s).det⁻¹) * a s, by simp [det_update, nnnorm_pos.1 (p.trans_le k)]⟩, ?_⟩⟩
  simp only [pi_norm_le_iff_of_nonempty]; refine fun i j => h _ ?_
  erw [sl_smul, mul_smul, entry_update]
  obtain rfl | e := eq_or_ne i 0
  · grw [update_self, height_site_le (b s).le, Pi.nnnorm_single, nnnorm_inv, ← k]; simp
  · rw [update_of_ne e]; exact le_sup_of_le_left ((b s).le ..)

theorem _root_.SteinbergForms.Leaf.Tame.of_mem {y : S → Roots ℂ_[ℓ]} {c d : ℝ} (p : 0 < c) (l : d < 1) (h : ∀ s, ‖y s‖ ∈ Set.Icc c d) : Tame 𝒰 y :=
  let ⟨C, _, k⟩ := Roots.exists_height_le ℂ_[ℓ] l; let ⟨e, p, m⟩ := Roots.exists_le_height ℂ_[ℓ] p
  ⟨⟨C, fun s => k _ (h s).2⟩, not_null.2 ⟨e, p, .of_forall fun s => m _ (h s).1⟩⟩

omit [NeZero n] in
theorem first_add_le (z : Shtuka K n) (u v) : z.first (u + v) ≤ max (z.first u) (z.first v) := by
  simp only [first, Pi.add_apply, add_smul, sum_add_distrib]; exact IsUltrametricDist.nnnorm_add_le_max ..
omit [NeZero n] in
theorem first_const_smul (z : Shtuka K n) (c : ℚ_[ℓ]) (u) : z.first (c • u) = ‖c‖₊ * z.first u := by
  simp only [first, Pi.smul_apply, smul_assoc, ← smul_sum, nnnorm_smul]

variable (K n) in
theorem exists_bounded {c d : ℝ} {δ : ℝ≥0} (p : 0 < c) (l : d < 1) (q : 0 < δ) : ∃ r < 1, ∀ z : Shtuka K n, log z.base ≠ 0 →
    ‖z.base‖ ∈ Set.Icc c d → z.Admissible δ → ∃ γ : SL(n, ℚ_[ℓ]), ‖(γ • z).entry‖ ≤ r := by
  by_contra! H
  choose z o m A H using fun r : Set.Iio (1 : ℝ) => H r r.2
  obtain ⟨𝒰, F⟩ := Ultrafilter.exists_le (atTop : Filter (Set.Iio (1 : ℝ)))
  have t : Tame 𝒰 _ := .of_mem p l m
  let L : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ]) :=
    { carrier := {l | Null 𝒰 fun s => (z s).first l}
      zero_mem' := by simpa [first] using Null.zero
      add_mem' a b := (a.max b).mono fun _ => first_add_le ..
      smul_mem' c _ a := (a.const_mul _).mono fun _ => (first_const_smul ..).le }
  let B : LinearMap.BilinForm ℚ_[ℓ] (Fin n → ℚ_[ℓ]) := dotProductBilin ℚ_[ℓ] ℚ_[ℓ]
  obtain k | k := Ultrafilter.eventually_or.1 (.of_forall (f := 𝒰.1) (A · (B.orthogonal L))) <;> obtain ⟨u, k⟩ := k.choice
  · obtain ⟨v, T⟩ := exists_limit (k.mono fun _ => And.left)
    have : v ∈ B.orthogonal (B.orthogonal L) := (Submodule.closed_of_finiteDimensional _).mem_of_tendsto T (k.mono fun _ k => k.2.1)
    rw [B.orthogonal_orthogonal ⟨fun u h => dotProduct_eq_zero _ h, fun u h => dotProduct_eq_zero _ fun w => (dotProduct_comm ..).trans (h w)⟩
      fun u v h => (dotProduct_comm v u).trans h] at this
    exact not_null.2 ⟨δ, q, k.mono fun s k => k.2.2.trans (by
      simpa only [sub_add_cancel] using ((z s).first_add_le (u s - v) v).trans (max_le_max_right _ (first_le _)))⟩ ((null_of_tendsto T).max this)
  obtain ⟨v, T⟩ := exists_limit (k.mono fun _ k => k.2.1)
  have m : v ∈ B.orthogonal L := (Submodule.closed_of_finiteDimensional _).mem_of_tendsto T (k.mono fun _ k => k.1)
  obtain ⟨-, -, ρ, e, -, R⟩ := t.size
  have N : Null 𝒰 fun s => ‖u s - v‖₊ ^ (z s).base.size := by simpa [Null, e.ne'] using Tendsto.nnrpow (null_of_tendsto T) R (.inr e)
  obtain ⟨r, l, h⟩ := bounded_of_limit o t (fun l h => (dotProduct_comm ..).trans (m l h)) fun h => not_null.2 ⟨δ, q, k.mono fun s k => k.2.2.trans <| by
    simpa only [sub_add_cancel] using (second_add_le (z := z s) (u s - v) v).trans (max_le_max_right _ (second_le (o s) _))⟩ (N.max h)
  obtain ⟨s, ⟨γ, h⟩, k⟩ := (h.and (F (eventually_ge_atTop ⟨r, l⟩))).exists
  exact (H s γ).not_ge (h.trans k)

end SteinbergForms.Leaf.Shtuka
