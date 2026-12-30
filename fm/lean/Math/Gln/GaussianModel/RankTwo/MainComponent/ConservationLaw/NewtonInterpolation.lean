import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Jets.Ideal

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Polynomial Points.Grid
open Integers.Orbits (Ordinary)
open GaussianFoundations.Motives (Qbar)
open Module (End)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {B : Primes τ} {𝒜 : Ordinary Q R K} {M n : ℕ}
  {E : Plane B 𝒜 M} {ι κ μ ρ γ : Type} [Finite ι] [Finite κ] [Finite μ] {ε : ℝ} {i w w' : ℝ} (Y : K.Mod Unit) [Avoids E.all Y]

theorem cut_apply {Z V : Type} [CommRing Z] [Nontrivial Z] [AddCommGroup V] [Module Z V] {L k : ℕ} (F : Fin L → V) (l) :
    ofOper (· %ₘ (X ^ k : Z[X])) F l = if l.1 < k then F l else 0 := by
  have (v : _) : (X ^ v : Z[X]) %ₘ X ^ k = if v < k then X ^ v else 0 := by
    split_ifs with h; exacts [(modByMonic_eq_self_iff (monic_X_pow k)).2 (by simpa), (modByMonic_eq_zero_iff_dvd (monic_X_pow k)).2 (pow_dvd_pow _ (not_lt.1 h))]
  rw [ofOper, ofMatrix_apply, Fintype.sum_eq_single l] <;> simp +contextual [this, apply_ite (fun f : Z[X] => f.coeff l), Fin.val_inj, eq_comm (a := l)]

namespace Plane
variable (E)

theorem avoids {X : K.Sub κ} (h : On 𝒜.sites X) : Avoids E.sites (sub X) := ⟨by sites [E.disjoint]⟩

instance (T : ∀ j, (LocalRingAtPrime (B.p j))[X] → _) (Z) [h : Avoids E.sites Z] : Avoids E.sites ((E.op (ι := ι) (κ := κ) fun j => ofOper (T j)).submodulePreimage Z) :=
  ⟨Lies.lies_submodulePreimage h.1 (On.mono (E.on_oper T) E.disjoint.subset_compl_right)⟩

theorem shorter [Bounded Y] {s : Finset ρ} {U U' V : E.PolynomialSubmodules κ} {a G : ρ → E.Maps κ κ} {Z : ρ → K.Mod κ} {Z'} [∀ r, Full (Z r)] [Full Z']
    (h : ∀ᶠ j in τ.𝒰, ∀ F ∈ U j, ∃ F' ∈ U' j, ∀ r ∈ s, a r j F - G r j F' ∈ V j) (g : ∀ r ∈ s, (E.op (G r)).act Z' ⊔ E.mod V Y ≤ Z r) :
    Shorter (E.mod U Y) (s.inf fun r => (E.op (a r)).submodulePreimage (Z r)) (E.mod U' Y) Z' := by
  obtain ⟨f, rfl⟩ : ∃ f : E.Maps κ κ, (fun j => (f j).range) = U := ⟨_, funext fun _ => range_onto _⟩
  have : ∀ᶠ j in τ.𝒰, ∃ b : End _ (E.Pol κ j), b.range ≤ U' j ∧ ∀ r ∈ s, (a r j ∘ₗ f j - G r j ∘ₗ b).range ≤ V j := h.mono fun j h => by
    let e := Module.Free.chooseBasis (LocalRingAtPrime (B.p j)) (E.Pol κ j)
    choose b u w using fun i => h _ ⟨e i, rfl⟩
    have (f : End (LocalRingAtPrime (B.p j)) (E.Pol κ j)) (X) (h : ∀ i, f (e i) ∈ X) : f.range ≤ X :=
      LinearMap.range_le_iff_comap.2 (top_unique (e.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 h)))
    exact ⟨e.constr ℕ b, this _ _ (by simpa), fun k m => this _ _ fun i => by simpa using w i k m⟩
  obtain ⟨b, e⟩ := skolem.1 this
  have l := E.mod_mono Y (e.mono fun _ h => h.1)
  have key : Y.pow κ ⊓ (E.op b).submodulePreimage Z' ≤ (E.op f).submodulePreimage (s.inf fun r => (E.op (a r)).submodulePreimage (Z r)) := by
    refine act_le_iff.1 (Finset.le_inf fun r m => act_le_iff.1 (le_trans ?_ (g r m)))
    rw [← act_comp, op_comp, ← E.op_congr (a := fun j => G r j ∘ₗ b j + (a r j ∘ₗ f j - G r j ∘ₗ b j)) (by simp), op_add]
    refine (act_add_le ..).trans (sup_le_sup ?_ (le_trans ?_ (E.mod_mono Y (e.mono fun _ h => h.2 r m))))
    · rw [← op_comp, act_comp]; exact act_mono _ (act_le_iff.2 inf_le_right)
    · rw [mod_range]; exact act_mono _ inf_le_left
  rw [mod_range] at l ⊢; refine ⟨le_trans ?_ (len_mono_left l _), le_trans ?_ (gens_mono l le_rfl)⟩
  · rw [← len_preact, ← len_preact, ← len_inf _ ((E.op b).submodulePreimage Z')]; exact len_mono_right _ key (.inf .rfl within_of_full)
  · rw [← gens_preact, ← gens_preact, ← gens_inf _ ((E.op b).submodulePreimage Z')]; exact gens_anti _ key

theorem mod_coeffs (U) : E.mod (fun j => coeffs _ (U j)) Y = (E.fst.mod U * Y).pow κ := by
  rw [Rep.mod, ← act_diag_pow (E.fst.on _), ← op_compLeft, ← mod_range]; simp [LinearMap.range_compLeft, coeffs]

variable (κ) in
def low (w : ℝ) : E.PolynomialSubmodules κ := fun j => coeffs _ (cutAt _ _ ⌊w * E.var.Q j⌋₊).range

variable (κ) in
def box (i w : ℝ) : E.PolynomialSubmodules κ := fun j => deep _ _ _ (Q.len i j) ⊓ E.low κ w j

theorem box_mono {i'} (h : i' ≤ i) (l : w ≤ w') : E.mod (E.box κ i w) Y ≤ E.mod (E.box κ i' w') Y := E.mod_mono Y <| .of_forall fun j _ m =>
  ⟨fun k c => m.1 k (lt_of_lt_of_le (b := Q.len i' j) c (by unfold Width.len; gcongr)), fun k c => mem_range_cutAt.2 fun q e => mem_range_cutAt.1 (m.2 k c) q (le_trans (by gcongr) e)⟩

variable [PolyClosed R] [Q.Linear]

theorem cut_eq (i) : 𝒜.cut κ i = E.op fun j => ofOper (· %ₘ (X ^ Q.len i j : (LocalRingAtPrime (B.p j))[X])) :=
  E.oper_eq (.jet .zero _) _ (by simp [map_modByMonic _ (monic_X_pow _)])

theorem mod_deep (i) : E.mod (fun j => deep _ _ _ (Q.len i j)) Y = tail 𝒜 κ i Y := by
  have : E.mod (fun j => deep _ _ _ (Q.len i j)) Y ≤ sub (𝒜.deep κ i) := by
    rw [Acts.deep, E.cut_eq, ← preact_sub]; exact E.mod_le_ker Y (by simp +contextual [funext_iff, cut_apply]) _
  refine le_antisymm (le_inf (E.mod_le Y) this) fun x m => ?_
  have e := E.op_add (κ := κ) (fun j => .id - ofOper (· %ₘ (X ^ Q.len i j : (LocalRingAtPrime (B.p j))[X]))) fun j => ofOper (· %ₘ (X ^ Q.len i j : (LocalRingAtPrime (B.p j))[X]))
  simp only [sub_add_cancel, op_id, ← cut_eq] at e
  have z : sub.onMap (𝒜.cut κ i) x = 0 := by simpa [Acts.deep] using m.2
  refine E.act_mod_le Y (U := fun _ => ⊤) ?_ ((mem_act _).2 ⟨x, by simpa using m.1, by rw [← sub_eq_of_eq_add e]; simp [z]⟩)
  simp +contextual [cut_apply]

instance : Avoids E.sites (tail 𝒜 κ i Y) := 
  have := E.avoids (X := 𝒜.deep κ i) ((𝒜.on_oper (κ := κ) (κ' := κ) (.jet .zero (Q.len i))).preimage (Class.bot _))
  by unfold tail; infer_instance

instance [Bounded Y] : Bounded (tail 𝒜 κ i Y) := by unfold tail; infer_instance

theorem box_le : E.mod (E.box κ i w) Y ≤ tail 𝒜 κ i Y := E.mod_deep (κ := κ) Y i ▸ E.mod_mono Y (.of_forall fun _ => inf_le_left)

end Plane

namespace Mesh
variable (G : Mesh E ρ γ n ε) {s t : Finset ρ} {X : K.Mod κ}

def van (s : Finset ρ) (Z : ρ → K.Mod κ) : K.Mod κ := s.inf fun r => (E.op (G.ev κ r)).submodulePreimage (Z r)

instance {Z : ρ → K.Mod κ} [∀ r, Full (Z r)] : Full (G.van s Z) := by unfold van; infer_instance

@[gcongr] theorem van_mono {Z Z' : ρ → K.Mod κ} (l : t ⊆ s) (h : ∀ r, Z r ≤ Z' r) : G.van s Z ≤ G.van t Z' :=
  Finset.le_inf fun r m => (inf_le (l m)).trans (preact_mono _ (h r))

theorem twist_van (θ) (Z : ρ → K.Mod κ) : twist θ (G.van s Z) = G.van s fun r => twist θ (Z r) := by simp [van]

theorem pow_le_van {Z : ρ → K.Mod κ} (h : ∀ r, Y.pow κ ≤ Z r) : Y.pow κ ≤ G.van s Z := Finset.le_inf fun r _ => act_le_iff.1 ((E.act_le Y _).trans (h r))

theorem tail_le_van [PolyClosed R] [Q.Linear] {Z : ρ → K.Mod κ} (h : ∀ r, tail 𝒜 κ i Y ≤ Z r) : tail 𝒜 κ i Y ≤ G.van s Z :=
  Finset.le_inf fun r _ => act_le_iff.1 (le_trans (by rw [← E.mod_deep]; exact E.act_mod_le Y (.of_forall fun _ _ => ev_mem_deep)) (h r))

def rem (r : ρ) : Laurent.Op K := E.fst.hom fun j => mulJet _ (1 : Jet _ (G.y r j) (E.var.Q j / n))

theorem rk_rem (r) : rk (toMap (G.rem r)).range = (n : ℝ)⁻¹ := by
  have e (j) := jet_remainder (a := G.y r j) (Nat.div_le_self (E.var.Q j) n)
  rw [Lin.Map.range, Lin.Map.image, graph_toMap, relImage_top]; refine Laurent.Op.rk_range.trans ?_
  refine tendsto_nhds_unique (E.fst.rank (funext fun j => LinearMap.ext (by simp [mulJet, e]))) ((E.var.tendsto_order n).congr fun j => ?_)
  rw [mulJet, LinearMap.mulLeft_one, LinearMap.id_comp, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun s => ⟨_, e j s⟩),
    LinearMap.finrank_range_of_inj (Function.LeftInverse.injective (e j)), Jet.finrank_eq, Module.finrank_fin_fun]

theorem on_rem (r) : On E.sites (toMap (G.rem r)).range := Class.HasMap.image (by rw [Class.HasMap, graph_toMap]; exact E.fst.on _) (Class.top _)

theorem act_rem (r) : (diag κ (G.rem r)).act ⊤ = (sub (toMap (G.rem r)).range).pow κ := by simpa [Lin.Map.act] using congrArg (sub ·) (image_diag (κ := κ) (G.rem r) ⊤)

theorem act_ev_le (r) : (E.op (G.ev κ r)).act X ≤ (diag κ (G.rem r)).act ⊤ := by
  rw [E.op_congr (a := G.ev κ r) (b := fun j => (mulJet _ (1 : Jet _ (G.y r j) (E.var.Q j / n))).compLeft _ ∘ₗ G.ev κ r j)
    (.of_forall fun _ _ => ev_of_jet (Nat.div_le_self ..) fun _ => (one_mul _).symm), ← E.op_comp, E.op_compLeft, act_comp]
  exact act_mono _ le_top

theorem len_rem (r) (Y Z : K.Mod κ) [Avoids E.sites Y] [Avoids E.sites Z] [Bounded Y] [Full Z] :
    len (Y ⊓ (diag κ (G.rem r)).act ⊤) Z = (n : ℝ)⁻¹ * len Y Z := by rw [act_rem, len_inf_pow (G.on_rem r) Y Z, rk_rem]

variable [Bounded Y] (Z Z' : ρ → K.Mod κ) [∀ r, Avoids E.sites (Z r)] [∀ r, Avoids E.sites (Z' r)] [∀ r, Full (Z r)]

theorem len_le_sum (l : X ≤ Y.pow κ) (l' : X ≤ G.van s Z') : len X (G.van s Z) ≤ (n : ℝ)⁻¹ * ∑ r ∈ s, len (Y.pow κ ⊓ Z' r) (Z r) := by
  have : Bounded X := ⟨(within_of_full (Y := Y.pow κ)).mono l le_rfl⟩
  rw [mul_sum]; refine (len_finsetInf_le s X _ fun _ _ => within_of_full).trans (sum_le_sum fun r m => ?_)
  rw [len_preact, ← G.len_rem r]
  exact len_mono_left (le_inf (le_inf ((act_mono _ l).trans (E.act_le Y _)) (act_le_iff.2 (l'.trans (inf_le m)))) (G.act_ev_le r)) _

variable (κ) in
theorem exists_times {e : ∀ j, (LocalRingAtPrime (B.p j))[X]} {k : ℕ} (h : ∀ j, (e j).natDegree ≤ k * (E.var.Q j / n)) (z : 0 ≤ w) (l : k * (n : ℝ)⁻¹ + w ≤ w') (l' : w' ≤ 1) (j) :
    ∃ a : End (LocalRingAtPrime (B.p j)) (E.var.Block j), ∀ {F}, F ∈ E.low κ w j → a.compLeft _ F ∈ E.low κ w' j ∧
      ∀ r, G.ev κ r j (a.compLeft _ F) = (mulJet _ (aeval (Jet.var _ (G.y r j) (E.var.Q j / n)) (e j))).compLeft _ (G.ev κ r j F) :=
  (exists_mul (w := ⌊w * E.var.Q j⌋₊) (w' := ⌊w' * E.var.Q j⌋₊) (Q := E.var.Q j) (e j) (Nat.le_floor (by
    grw [h]; push_cast; grw [Nat.cast_div_le, Nat.floor_le (by positivity), ← l]; apply le_of_eq; ring))
    (Nat.floor_le_of_le (mul_le_of_le_one_left (by simp) l'))).imp fun a k F m =>
      ⟨fun l _ => (k _ (m l trivial)).1, fun r => ev_of_jet (Nat.div_le_self ..) fun l => by simp [← aeval_ofFn, (k _ (m l trivial)).2]⟩

variable [g : G.Good]

variable (κ) in
theorem exists_equation (z : 0 ≤ w) (l : #s * (n : ℝ)⁻¹ + w ≤ w') (l' : w' ≤ 1) : ∃ (a : ∀ j, End (LocalRingAtPrime (B.p j)) (E.var.Block j)) 
    (u : ∀ r j, Jet _ (G.y r j) (E.var.Q j / n)) (v : ρ → ∀ j, End (LocalRingAtPrime (B.p j)) (E.var.Block j)),
    (∀ j, ∀ F ∈ E.low κ w j, (a j).compLeft _ F ∈ E.low κ w' j ∧ (∀ r ∈ s, G.ev κ r j ((a j).compLeft _ F) = 0) ∧
      ∀ r, G.ev κ r j ((a j).compLeft _ F) = (mulJet _ (u r j)).compLeft _ (G.ev κ r j F)) ∧
    ∀ r ∉ s, ∀ᶠ j in τ.𝒰, ∀ F ∈ E.low κ w j, G.ev κ r j F = (v r j).compLeft _ (G.ev κ r j ((a j).compLeft _ F)) := by
  let e (j) := ∏ r ∈ s, (Polynomial.X - C (G.y r j)) ^ (E.var.Q j / n)
  let u (r j) := aeval (Jet.var _ (G.y r j) (E.var.Q j / n)) (e j)
  choose a k this using G.exists_times κ (e := e) (by simp [e, natDegree_prod, X_sub_C_ne_zero]) z l l'
  refine ⟨a, u, fun r j => mulJet _ (Ring.inverse (u r j)), fun j F m => ⟨k j m, fun r h => ?_, this j m⟩, fun r h => ?_⟩
  · have z : u r j = 0 := (map_prod ..).trans (prod_eq_zero h (by simpa using Jet.var_pow))
    rw [this j m, show aeval _ (e j) = _ from z]; ext l : 1; simp [mulJet]
  filter_upwards [s.eventually_all.2 fun r' m => g.rows (ne_of_mem_of_not_mem m h).symm] with j h F m
  have v : IsUnit (u r j) := by
    have := (IsCoprime.prod_right fun r' m => (isCoprime_X_sub_C_of_isUnit_sub (h r' m)).pow (m := E.var.Q j / n) (n := E.var.Q j / n)).map
      (aeval (Jet.var _ (G.y r j) (E.var.Q j / n))).toRingHom
    simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, map_sub, aeval_X, aeval_C, Jet.var_pow, isCoprime_zero_left] using this
  rw [this j m, ev, ev_apply, mulJet_ofPoly (Nat.div_le_self ..), mulJet_ofPoly (Nat.div_le_self ..), ← mul_assoc, ← C_mul, Ring.inverse_mul_cancel _ v, C_1, one_mul]

theorem len_le_inf (d : Disjoint s t) (z : 0 ≤ w) (l : #s * (n : ℝ)⁻¹ + w ≤ w') (l' : w' ≤ 1) :
    len (E.mod (E.box κ i w) Y) (G.van t Z) ≤ len (E.mod (E.box κ i w') Y ⊓ G.van s Z) (G.van t Z) := by
  obtain ⟨a, _, v, h, k⟩ := G.exists_equation κ z l l'
  refine (E.shorter Y (U' := fun j => E.box κ i w' j ⊓ s.inf fun r => (G.ev κ r j).ker) (V := fun _ => ⊥) (Z' := G.van t Z)
    (G := fun r j => (v r j).compLeft _ ∘ₗ G.ev κ r j) ?_ fun r m => ?_).1.trans (len_mono_left (le_inf
      (E.mod_mono Y (.of_forall fun _ => inf_le_left)) (Finset.le_inf fun r m => E.mod_le_ker Y (by exact .of_forall fun _ _ h => Submodule.mem_finsetInf.1 h.2 r m) _)) _ within_of_full)
  · filter_upwards [t.eventually_all.2 fun r m => k r (disjoint_right.1 d m)] with j k F m
    exact ⟨_, ⟨⟨mem_deep.2 fun l c => (congrArg (a j) (m.1 l c)).trans (map_zero _), (h j F m.2).1⟩, Submodule.mem_finsetInf.2 (h j F m.2).2.1⟩,
      fun r e => sub_eq_zero.2 (k r e F m.2)⟩
  rw [E.mod_bot, sup_bot_eq, ← E.op_comp, act_comp]; exact (act_mono _ (act_le_iff.2 (inf_le m))).trans (E.act_compLeft ..)

variable [PolyClosed R] [Q.Linear]

theorem sum_le_len (l : #s * (n : ℝ)⁻¹ ≤ w) (l' : w ≤ 1) : (n : ℝ)⁻¹ * ∑ r ∈ s, len (tail 𝒜 κ i Y) (Z r) ≤ len (E.mod (E.box κ i w) Y) (G.van s Z) := by
  induction s using Finset.cons_induction with
  | empty => simp [len_nonneg]
  | cons r s m ih =>
    rw [sum_cons, van, inf_cons, inf_comm, len_inf_eq _ (s.inf _) (Lin.Map.submodulePreimage _ (Z r)) within_of_full, add_comm, mul_add]
    refine add_le_add (ih (le_trans (by gcongr; exact subset_cons m) l)) ?_
    have := G.len_le_inf Y Z (i := i) (w := (n : ℝ)⁻¹) (disjoint_singleton_right.2 m) (by simp) (by simpa [add_mul] using l) l'
    simp only [van, inf_singleton] at this; refine le_trans ?_ this
    rw [len_preact, ← G.len_rem r]; refine len_mono_left (le_trans (b := (diag κ (G.rem r)).act (tail 𝒜 κ i Y)) ?_ ?_) _
    · rintro _ ⟨m, k⟩; obtain ⟨x, -, rfl⟩ := (mem_act _).1 k
      have : G.rem r * G.rem r = G.rem r := by
        rw [rem, ← map_mul]; exact congrArg _ (funext fun j => LinearMap.ext (by simp [mulJet, jet_remainder (Nat.div_le_self ..)]))
      have : diag κ (G.rem r) * diag κ (G.rem r) = diag κ (G.rem r) := by ext x k; simpa using DFunLike.congr_fun this (x k)
      exact (mem_act _).2 ⟨_, m, by rw [← Lin.Map.mul_apply, ← Hom.onMap_mul, this]⟩
    rw [rem, ← E.op_compLeft, ← E.mod_deep, E.act_mod Y (G.ev κ r)]
    refine E.act_mod_le Y (.of_forall fun j F m => ?_)
    rw [Plane.box, Plane.low, inv_mul_eq_div, Nat.floor_div_eq_div]; exact exists_ev (Nat.div_le_self ..) m

end Mesh
end RankTwoForms.Component.JetRanks
