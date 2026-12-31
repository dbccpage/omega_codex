import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.CommonValuedField
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.ThreeCircles
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Basic

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop
open SteinbergRankThree.Limit (Scaled)
open Maass.Adic (Scalars)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] {I J : Type} {𝒰 : Ultrafilter I}

def Residues (J : Type) (K : Lin) [Tensor K] [ValuedField K] : Prop := ∃ u : J → Bop K, (∀ r, (u r).On ∅ ∧ ‖u r‖ ≤ 1) ∧ Pairwise fun a b => ∃ v : Bop K, (v.On ∅ ∧ ‖v‖ ≤ 1) ∧ (u a - u b) * v = 1

variable (K) in
theorem residues_adic (σ : Scale) [AdicField σ K] : Residues ℕ K := by
  obtain ⟨ω, l, d⟩ := Sheets.Circles.exists_residues
  have k {c : Half.Cl} (h : ‖c‖ ≤ 1) : (scalarOp (σ := σ) K fun _ => c).On ∅ ∧ ‖scalarOp (σ := σ) K fun _ => c‖ ≤ 1 := ⟨on_scalarOp .., by
    obtain rfl | z := eq_or_ne c 0
    exacts [by simp, (norm_scalarOp (t := 0) (.of_forall fun _ => z) (by simpa using (tendsto_natCast_atTop_atTop.comp σ.tendsto_N).const_div_atTop (Real.logb _ ‖c‖))).trans_le (by simp)]⟩
  refine ⟨_, fun r => k (l r), fun a b n => ⟨_, k ((norm_inv _).trans_le (inv_le_one_of_one_le₀ (show 1 ≤ ‖ω a - ω b‖ from d n))), ?_⟩⟩
  have e := scalarOp_add (σ := σ) (K := K) (c := fun _ => ω a - ω b) (d := fun _ => ω b)
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right, ← scalarOp_mul, mul_inv_cancel₀ (norm_pos_iff.1 (one_pos.trans_le (d n))), scalarOp_one]

theorem Residues.pow (h : Residues ℕ K) (V : ValuedPow 𝒰 1 K) {π : I → Finset J} (t : Tendsto π 𝒰 atTop) : Residues J V.K := by
  obtain ⟨u, int, h⟩ := h
  choose f inj using fun i => Set.countable_iff_exists_injOn.1 (π i).countable_toSet
  let term {a : I → Bop K} (h : ∀ i, (a i).On ∅ ∧ ‖a i‖ ≤ 1) : Sheets.terms I K := ⟨a, fun i => norm_le_iff.1 (by simpa using (h i).2), ∅, by simp, (h · |>.1)⟩
  have k {a} (h) : (Sheets.limOp V (@term a h)).On ∅ ∧ ‖Sheets.limOp V (term h)‖ ≤ 1 := ⟨Sheets.on_limOp _ _ (.of_forall (h · |>.1)), Sheets.norm_limOp_le ..⟩
  refine ⟨_, fun r => k (int <| f · r), fun a b n => ?_⟩
  have ex (i) : ∃ v : Bop K, (v.On ∅ ∧ ‖v‖ ≤ 1) ∧ (f i a ≠ f i b → (u (f i a) - u (f i b)) * v = 1) :=
    (em _).elim (fun n => (h n).imp fun _ k => ⟨k.1, fun _ => k.2⟩) fun e : ¬f i a ≠ f i b => ⟨_, int 0, (absurd · e)⟩
  choose v i e using ex
  refine ⟨_, k i, ?_⟩
  rw [← map_sub, ← map_mul, ← map_one (Sheets.limOp V)]
  refine Bop.ext (Lin.Map.graph_injective ?_)
  rw [Sheets.graph_limOp, Sheets.graph_limOp]
  refine V.lim_congr ?_
  filter_upwards [t.eventually_ge_atTop {a}, t.eventually_ge_atTop {b}] with i x y
  exact congr((Bop.val $(e i ((inj i).ne (x (by simp)) (y (by simp)) n))).graph)

theorem Residues.lim [Countable I] {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)] {M : I → ℝ} (h : ∀ i, Residues J (Ω i)) {V : ValuedProd 𝒰 Ω M}
    (v : Scaled V) : Residues J V.K := by
  have k {a : ∀ i, Bop (Ω i)} (h : ∀ i, (a i).On ∅ ∧ ‖a i‖ ≤ 1) : ∃ b, Goes V a b ∧ b.On ∅ ∧ ‖b‖ ≤ 1 :=
    have d : ∀ᶠ i in 𝒰, Deep (0 * M i) (a i) := .of_forall fun i => by simpa [Deep] using (h i).2
    (exists_goes v d).imp fun _ g => ⟨g, g.lies (h · |>.1), by simpa [Deep] using g.deep v d⟩
  choose u int h using h
  choose w goes int using fun r => k (int · r)
  refine ⟨w, int, fun a b n => ?_⟩
  choose x i e using (h · n)
  exact (k i).imp fun _ g => ⟨g.2, (((goes a).sub (goes b)).mul g.1).unique .one (.of_forall e)⟩

theorem Residues.spread (h : Residues (Option J) K) : Spread J K := by
  obtain ⟨u, int, h⟩ := h
  let z (r) : Scalars K := (⟨(u r).val, (int r).1⟩ : (On (L := K) ∅).subring Unit)
  have k {a b} (n : a ≠ b) : Order (z a - z b) 0 := by
    obtain ⟨v, i, e⟩ := h n
    have le {x : Bop K} (h : ‖x‖ ≤ 1) : x.val.act (ball 0) ≤ ball 0 := norm_le_iff.1 (by simpa)
    replace e : (z a - z b).val * v.val = 1 := congrArg Bop.val e
    have eq : (z a - z b).val.act (ball 0) = ball 0 := le_antisymm ((act_sub_le ..).trans (sup_le (le (int a).2) (le (int b).2)))
      (le_of_eq_of_le (by rw [← act_mul, e, act_one]) (act_mono _ (le i.2)))
    exact .of_ball (fun z => by simpa [z] using congrArg (fun M => rk (span M)) eq) eq
  exact ⟨fun r => z r - z none, fun _ => k (by simp), fun a b n => by simpa using k (a := a) (b := b) (by simpa)⟩

omit [SteinbergRankThree.Datum] in
theorem scaled_again [Countable I] {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)] {M : I → ℝ} {V : ValuedProd 𝒰 Ω M} {𝒱 : Ultrafilter ℕ} {W : ValuedPow 𝒱 1 V.K}
    (v : Scaled V) (w : Scaled W) : Scaled (again V W) := 
  ⟨(v.1 ·.2), fun s => (w.2 s).trans (Eq.trans (by rw [mul_one, v.2 s]) (again_lim V W _).symm)⟩

end SteinbergForms.Canonical.Types
