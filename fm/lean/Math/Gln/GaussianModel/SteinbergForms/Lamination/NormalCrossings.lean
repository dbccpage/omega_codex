import Gln.GaussianModel.SteinbergForms.Lamination.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.MonomialIdeals
import Gln.GaussianModel.SteinbergForms.HalfSpace.Ideals.DiagonalWeight
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

theorem nnnorm_coord_sub [SteinbergRankThree.Datum] {m} (y z : Hs m) : ‖coord y - coord z‖₊ = ‖y.vec - z.vec‖₊ :=
  eq_of_forall_ge_iff fun c => by simp [pi_nnnorm_le_iff, Fin.forall_fin_succ' (n := m), Hs.coord_eq]

theorem Slot.isAxis_gap [SteinbergRankThree.Datum] {P : Type} [Leaf P] {m 𝕜} (S : Slot P (Hs m)) {φ} (h : IsFn 𝕜 φ) (e : ∀ z y, φ (S.set z y) = φ z) :
    S.IsAxis φ fun z => gap (φ z) (S.get z) := ⟨⟨𝕜, h⟩, e, by simp, fun R =>
  let ⟨R', l⟩ := h.exists_mapsTo R
  (exists_gap_le (m := m) (R ⊔ R')).imp fun C k z r => by
    simpa only [nnnorm_coord_sub, gap_comm (φ z)] using k _ (region_mono le_sup_left (S.get_mem r)) _ (region_mono le_sup_right (l r))⟩

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι α : Type}

structure IsForest (e : ι → Edge V) : Prop where
  injective : Injective fun k => (e k).tip
  depth : ∃ d : V → ℕ, ∀ k u, (e k).start = .inl u → d u < d (e k).tip

namespace Edge
variable (e : Edge V)

@[simp] theorem dist_le_one (δ j z) : e.dist δ j z ≤ 1 := gap_le_one ..
@[fun_prop] theorem continuous_addr (δ) : Continuous (e.addr δ) := by unfold addr; cases e.start <;> dsimp <;> fun_prop

theorem base_update [DecidableEq V] {v} (h : e.start ≠ .inl v) (δ z y) : e.base δ (update z v y) = e.base δ z := by
  unfold base
  rcases k : e.start with a | _
  · simp [show a ≠ v by rintro rfl; exact h k]
  · rfl

variable [Fintype V]

theorem exists_isFn : ∃ 𝕜, IsFn 𝕜 fun z : V → Hs₂ => e.start.elim z Prod.snd := by
  rcases e.start with u | x
  exacts [⟨⊥, isFn_apply u⟩, (Coef.eventually_has x.2).exists.imp fun _ => isFn_point]

variable {e} in
theorem mem_ker {L : Cuts K (V → Hs₂) (V → LeafGroup)} {ψ s} :
    s ∈ e.ker L ψ ↔ ∀ δ t Z, MeasurableSet Z → (∀ g ∈ Z, (e.addr δ g, t) ∈ ψ) → L.only Z s ∈ L.boxIdeal (e.dist δ) t := by
  simp only [ker, Submodule.mem_iInf, Submodule.mem_comap]

variable [DecidableEq V]

def slot (j : Fin 2) : Slot (V → Hs₂) (Hs m) := (Slot.pi e.tip).comp (.pi j)

theorem isAxis (h : e.start ≠ .inl e.tip) (δ j) : (e.slot j).IsAxis (e.base δ · j) (e.dist δ j) :=
  (e.slot j).isAxis_gap ((isFn_apply j).comp (isFn_pair_smul e.exists_isFn.choose_spec _)) fun z _ => congrFun (e.base_update h δ z _) j

theorem dist_slot (e' : Edge V) (h : e'.start ≠ .inl e.tip) {j k} (n : e'.tip = e.tip → k ≠ j) (δ z y) : e'.dist δ k ((e.slot j).set z y) = e'.dist δ k z := by
  by_cases t : e'.tip = e.tip <;> simp [dist, slot, Slot.pi, e'.base_update h, t, n]

end Edge

theorem IsForest.isAxes [Fintype V] [DecidableEq V] {e : ι → Edge V} (h : IsForest e) (δ : ι → D'ˣ) (S) {f : (V → Hs₂) → α}
    (keep : ∀ k z y, f (update z (e k).tip y) = f z) : IsAxes (uncurry fun k => (e k).dist (δ k)) S f :=
  let ⟨d, l⟩ := h.depth
  ⟨fun n => d (e n.1).tip, fun n _ => ⟨_, _, _, _, ⟨(e n.1).isAxis (fun k => (l _ _ k).false) _ n.2, fun _ _ => keep ..⟩, fun k _ ne le =>
    (e n.1).dist_slot (e k.1) (fun x => (l _ _ x).not_ge le) (fun a b => ne (Prod.ext (h.injective a) b)) _⟩⟩

end SteinbergForms.Lam
