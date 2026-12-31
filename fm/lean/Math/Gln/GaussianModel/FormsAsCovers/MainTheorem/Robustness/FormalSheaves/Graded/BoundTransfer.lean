import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.LayerCosets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.ColumnFiltration

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Layer
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand Diagonal Image Steady Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late)
open GaussianFoundations.TestsBoundedBy (even odd)
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
local notation "𝕐" => M.X.geometry.toSpace
set_option maxHeartbeats 800000

variable {H ℒ 𝔎 Λ W ι κ : Type} [Group H] [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} [Ring Λ] [AddCommGroup W] [Module Λ W] {G : Gauge Λ} [Fintype κ]

section
variable {R R' 𝔻 : Type} [Sections R] [Ring R'] [AddCommGroup 𝔻] (const : consts R →+* Module.End Λ W) (k : 𝔻 → (consts R)ˣ) {𝓢 : Graded 𝔻 R'} {φ φ' : 𝔻 → 𝔻 → R' → consts R}
  {A : Set (𝔻 × R')} {Y Y' Z Z' : 𝔻 → Submodule Λ W} {D : 𝔻}

def Back (Z Z' : 𝔻 → Submodule Λ W) : Prop := ∃ N N', IsUnitTranslate const k N N' ∧ N ≤ Z ∧ Z' ≤ N'

variable {const k}

theorem Back.sup (y : IsUnitTranslate const k Y Y') : Back const k Z Z' → Back const k (Y ⊔ Z) (Y' ⊔ Z') | ⟨_, _, a, b, c⟩ => ⟨_, _, y.sup a, sup_le_sup_left b _, sup_le_sup_left c _⟩

theorem Back.len (y : IsUnitTranslate const k Y Y') : Back const k Z Z' → G (Y D) (Z D) ≤ G (Y' D) (Z' D)
  | ⟨_, _, a, b, c⟩ => (G.anti_right (b D)).trans ((y.len G a D).trans_le (G.anti_right (c D)))

theorem Back.cokernelLength_le_of_isMirror (h : IsMirror 𝓢 φ φ' k) (sub : A ⊆ 𝓢.all) (y : IsUnitTranslate const k Y Y') (b : Back const k Z Z') : cokernelLength₂ G const φ A Z Y D ≤ cokernelLength₂ G const φ' A Z' Y' D := by
  rw [Layer.cokernelLength₂, Layer.cokernelLength₂, sup_comm, sup_comm (Z' D)]; exact (b.sup (h.prods sub y)).len (h.prods sub .top)

theorem cokernel_anti (l : Y ≤ Y') : cokernelLength₂ G const φ A Z Y' D ≤ cokernelLength₂ G const φ A Z Y D := G.anti_right (sup_le_sup_left (prods_mono subset_rfl l D) _)

end

variable {ν : Bool → ℝ} {τ : Bool → ℚ} (const : consts M.X.Lim →+* Module.End Λ W)

structure Stage.Relates (s : Stage Q mem ν τ) (𝔫 : Gens (𝕊).R) (Z₁ : ℚ → Submodule Λ W) (Z : ℚ × ℚ → Submodule Λ W) : Prop where
  back : ∃ k, IsMirror s.𝓢 (s.flat false) (s.flat true) k ∧ Back const k Z (Z₁ ·.2)
  rels : s.times const false 𝔫 ⊤ ≤ Z
  all (E : ℚ × ℚ) (ξ : W) : ξ - const (s.flat false E E 1) ξ ∈ Z E

variable {const}

theorem Stage.relates (s : Stage Q mem ν τ) {D : ι → ℚ} {q : ι → κ → M.X.Lim} {U a x} (shut : ∀ r, IsConstantStable const (U r)) (h : ∀ r i, s.Has (D r) (q r i)) (m : s.Has a x)
    (c : IsScalar x) (𝔫) : s.Relates const 𝔫 (colon const (evens (s.π true)) (a, x) (rel const (s.π true) D q U)) (s.null const false a x D q U ⊔ s.times const false 𝔫 ⊤) := by
  obtain ⟨k, mirror⟩ := s.exists_mirror
  refine ⟨⟨k, mirror, s.null const false a x D q U, s.null const true a x D q U, mirror.colon (m.unsharedSection true) (mirror.rows (h · · |>.side true) shut), le_sup_left,
    s.le_null const h m c⟩, le_sup_right, fun E ξ => Submodule.mem_sup_left ?_⟩
  rw [null, colon, Submodule.mem_comap, map_sub, act_mul (s.isRep false) (by rw [add_sub_cancel_left]; exact m.unsharedSection true) (s.𝓢.one_mem' E), mul_one, sub_self]
  exact zero_mem _

namespace Stage.Relates
variable {P : LayerParameters Q mem H 𝓒} {p : P.Place} (X : P.Layers) {s : Stage Q mem (fun _ => P.ν) fun _ => P.τ} {Z₁ : ℚ → Submodule Λ W} {Z : ℚ × ℚ → Submodule Λ W}
  (h : s.Relates const p.rels Z₁ Z) {e : ℝ≥0∞}
include h

theorem after (E i j) : s.times const false (p.bot X (i, j)) ⊤ E ≤ Z E ⊔ ⨆ k > j, s.times const false (p.top X (i, k)) ⊤ E :=
  (s.times_after const false _ _ j E).trans (sup_le_sup_right (h.rels E) _)

theorem top (E i) : ⊤ ≤ Z E ⊔ ⨆ k, s.times const false (p.top X (i, k)) ⊤ E := fun ξ _ => by
  obtain ⟨j, m⟩ := Set.mem_iUnion.1 X.chain.one
  have m : (0, 1) ∈ p.top X (i, j) := ⟨_, m, congrArg (Prod.mk 0) (map_one _)⟩
  exact Submodule.mem_sup.2 ⟨_, h.all E ξ, _, Submodule.mem_iSup_of_mem j (mem_prods (A := s.cut (p.top X (i, j))) (p := (0, 1))
    ⟨⟨.of_fixed smul_one, _, m, 1, by simpa using (𝕊).one_mem, mul_one _⟩, s.𝓢.one_mem⟩ (sub_zero E) (ξ := ξ) trivial), sub_add_cancel ..⟩

theorem mixed {x E} (m : x ∈ s.𝓢.all) (c : IsScalar x.2) (mean : p.Mean X
    (fun ω => cokernelLength₂ G const (s.flat true) (s.cut (p.top X ω)) (s.times const true (p.bot X ω) ⊤ ⊔ (Z₁ ·.2)) (prods const (s.flat true) {x} ⊤) E) e) :
    𝓒.index p.l * G ⊤ (Z E ⊔ prods const (s.flat false) {x} ⊤ E) ≤ e := by
  obtain ⟨k, mirror, back⟩ := h.back
  replace m := Set.singleton_subset_iff.2 m
  refine (ENNReal.mul_le_mul_iff_right (a := Fintype.card p.I) (by simp) (by simp)).1 (le_trans ?_ mean)
  rw [mul_left_comm, Fintype.sum_prod_type, ← nsmul_eq_mul (Fintype.card _)]
  refine mul_le_mul_right (Finset.card_nsmul_le_sum _ _ _ fun i _ => ?_) _
  have := tail_le G (fun j => s.times const false (p.top X (i, j)) ⊤ E) ⊥ (Z E ⊔ prods const (s.flat false) {x} ⊤ E) isUpperSet_univ
  simp only [Set.mem_univ, iSup_true, Pi.bot_apply, iSup_bot, sup_bot_eq, bot_sup_eq] at this
  refine (G.mono_left (h.top X E i)).trans ((G.sup_le_add ..).trans ((add_le_of_nonpos_left (G.eq_zero le_sup_left).le).trans (this.trans (Finset.sum_le_sum fun j _ => ?_))))
  replace back := (back.sup (mirror.prods (s.cut_subset (p.bot X (i, j))) .top)).cokernelLength_le_of_isMirror (G := G) (D := E) mirror (s.cut_subset (p.top X (i, j))) (mirror.prods m .top)
  rw [cokernelLength₂, Pi.sup_apply] at back
  refine back.trans' (G.anti_right (sup_le (sup_le ((h.after X E i j).trans (sup_le_sup_right le_sup_left _)) (le_sup_of_le_left le_sup_left)) (le_sup_of_le_left (le_sup_of_le_right ?_))))
  rw [← prods_comm (s.isRep false) m (s.cut_subset _) fun _ e _ _ => e ▸ c.commute _]; exact prods_mono subset_rfl le_top E

theorem filtered {m : ℝ≥0} {𝓓 𝓣 : Finset ℚ} {K w T r ε good Z'} {ϑ : X.J → M.X.Lim} {D : ι → ℚ} {q : X.J → ι → κ → M.X.Lim} {U} {cost : X.J → ℝ≥0∞} (shut : ∀ r, IsConstantStable const (U r))
    (size : .ofReal (P.ν / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m) (sum : ∑ j, cost j ≤ r)
    (serves : ∀ j, let F (𝔞 : p.I × X.J → Gens (𝕊).R) (ω : p.I × Fin (𝓒.index p.l)) := img false (s.Φ false) T (s.cut (𝔞 (ω.1, j)))
      ∃ (β : Type) (_ : Fintype β) (u : β → _), Fintype.card β ≤ Fintype.card p.I * cost j ∧ Serves 𝕐 (F (p.top X)) (F (p.bot X)) (F (p.top X)) w 𝓣 (Fintype.card p.I * ε) Λ s.𝓡 u)
    (mϑ : ∀ j, s.Has K (ϑ j)) (c : ∀ j, IsScalar (ϑ j)) (mq : ∀ j r i, s.Has (D r) (q j r i))
    (g : ∀ j, (good : _ → _ → Prop) (prods const (evens (s.π false)) {(K, ϑ j)} ⊤) (rel const (s.π false) D (q j) U)) (mt : ∀ t ∈ 𝓓, t ∈ 𝓣 ∧ t - K ∈ 𝓣)
    (near : ∀ t ∈ 𝓓, 𝓒.index p.l * G (Z (t, T)) ((Z' : ℚ → _) t) ≤ ε) (small : ∀ t ∈ 𝓓, p.Mean X (fun ω =>
      G (s.times const true (p.top X ω) (s.rowsOn const false true D (q ω.2) U) (t, T)) (s.times const true (p.bot X ω) ⊤ (t, T) ⊔ Z₁ T) +
      cokernelLength₂ G const (s.flat true) (s.cut (p.top X ω)) (s.times const true (p.bot X ω) ⊤ ⊔ (Z₁ ·.2)) (prods const (s.flat true) {unsharedSection Q mem false (K, ϑ ω.2)} ⊤) (t, T)) e) :
    Filtered G const (s.π false) s.𝓡 𝓓 w good Z' (𝓒.index p.l) r (e + (Fintype.card X.J * m + (2 * Fintype.card X.J + 1) * (1 + Fintype.card X.J * m)) * ε) := by
  obtain ⟨k, mirror, back⟩ := h.back
  have sub (𝔞) : img false (s.Φ false) T (s.cut 𝔞) ⊆ s.𝓡.all := Set.image_subset_iff.2 fun p m => by simpa using! s.maps false (Graded.mem_sub m.2 (0, T))
  have eq (𝔞) (Y : ℚ → Submodule Λ W) (t) : _ = s.times const false 𝔞 (Y ·.1) (t, T) := s.prods_img const false 𝔞 Y T t
  have eq' (𝔞 t) : _ = s.times const false 𝔞 ⊤ (t, T) := eq 𝔞 ⊤ t
  refine filtered_of (A := fun ω => img false (s.Φ false) T (s.cut (p.top X ω))) (B := fun ω => img false (s.Φ false) T (s.cut (p.bot X ω))) (Z := (Z ⟨·, T⟩)) (s.thick const false size)
    (rep_evens (s.model false) s.full) (fun _ => ⟨sub _, sub _⟩) sum serves (mϑ · |>.1) (c · |>.commute) (fun j _ _ _ m => (over_rel (s.model false) s.full shut (mq j · · |>.1)).bot m)
      g mt near (fun t i j => by simpa only [eq'] using h.after X (t, T) i j) (fun t i => by simpa only [eq'] using h.top X (t, T) i) fun t i => (small t i).mono (fun ω => ?_) le_rfl
  replace back := back.sup (mirror.prods (s.cut_subset (p.bot X ω)) .top)
  refine add_le_add (le_trans (le_of_eq ?_) (back.len (Y := s.times const false (p.top X ω) (s.rowsOn const false false D (q ω.2) U)) (D := (t, T))
    (mirror.prods (s.cut_subset _) (mirror.rows (mq ω.2 · · |>.side false) shut))))
    (le_trans (le_of_eq ?_) (back.cokernelLength_le_of_isMirror mirror (s.cut_subset _) (mirror.prods (Set.singleton_subset_iff.2 ((mϑ ω.2).unsharedSection false)) .top)))
  · rw [eq', eq, s.rowsOn_eq const false (mq ω.2)]; unfold times; rw [prods_proj (s.isRep false) (s.cut_subset _)]; rfl
  · rw [cokernelLength₂, cokernelLength₂, Pi.sup_apply, eq', eq', eq, ← Set.image_singleton (f := unsharedSection Q mem false), s.prods_unsharedSection (𝔵 := {_}) const false (s.cut_subset _) fun _ e => e ▸ mϑ ω.2]
    simp only [spread, prods_singleton, evens, (c _).odd_eq_self, (c _).ev_eq, Pi.sup_apply, second, Bool.cond_false]

end Stage.Relates
end FormsAsCovers.Blur.ModuleRanks.Layer
