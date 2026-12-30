import Gln.GaussianModel.RankTwo.Planes.BoundedLines.BubbleDecomposition
import Gln.GaussianModel.RankTwo.Planes.Codes.ColouredBoxValues

noncomputable section
namespace RankTwoForms.Planes.Bounded
open GaussianFoundations Maass Lin.Sub Reduction Lattices Pascal Codes Shadow Filter Finset
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L K : Lin} [World L] [Ranked K] {W : AllFields τ L} {φ : Spec L K} {P : Board} {ϱ l : ℝ}

variable (τ P ϱ l) in
structure Polys where
  f (i : τ) : Pt → triangle (P.s * τ.N i) (P.w * τ.N i) → FldInt
  zero : P.α = 0
  top : P.pts = ⊤
  pos : 0 < l
  int : ∀ᶠ i in τ.𝒰, ∀ m, IsInt fldRange P.α (P.s * τ.N i) (P.w * τ.N i) fun t => intEmb (f i t m)
  le : ∀ᶠ i in τ.𝒰, polys P.α (P.s * τ.N i) (P.w * τ.N i) ≤ .span Qbar (.range fun m t => intEmb (f i t m))
  small : ∀ᶠ i in τ.𝒰, ∀ m t, ‖site P (τ.N i) t‖ ≤ Adele.cellSize * ϱ → ‖toArch (f i t m)‖ ≤ Real.exp (l * τ.N i)

variable (τ ϱ) in
theorem exists_polys [Heights] : ∃ C : ℝ, ∀ (P : Board) l, P.α = 0 → P.pts = ⊤ → (P.area : ℝ) = P.s * P.w → (P.w : ℝ) ≤ P.s → 0 < l →
    C * (P.area.skew * (P.s * Real.log (size P.B))) ≤ l → Nonempty (Polys τ P ϱ l) :=
  (Heights.exists_basis_zero (Adele.cellSize * ϱ)).imp fun C H P l z top a w p le => by
    obtain ⟨f, H⟩ := skolem.1 (τ.tendsto_N.eventually (H P z w a))
    choose! g e using fun x => @exists_intEmb x
    refine ⟨fun i t m => g (f i m t), z, top, p, ?_, ?_, ?_⟩ <;> filter_upwards [H] with i ⟨int, span, small⟩ <;> have e m t := e _ ((int m).mem t)
    · simpa only [e]
    · simpa only [e]
    refine fun m t h => ArchOf.norm_le_iff.2 fun v => ?_
    obtain ⟨σ, q⟩ := Problem.exists_embedding v.embedding
    grw [← le, ← small m t (fun j => (norm_le_pi_norm _ j).trans h) σ]
    exact (congrArg _ ((DFunLike.congr_fun q _).symm.trans (congrArg σ (e m t)))).le

theorem ht_graph_le {ι κ : Type} [Finite ι] [Finite κ] {f : L.Map ι κ} {U : L.Div} (m : f.Mor 0 fun _ => U) (p : 0 ≤ U) : ht f.graph ≤ ddeg U * rk f.range := by
  have a := vol_sub_le_of_le (D := Sum.elim 0 fun _ => U) (V := U) (by simp [p]) (show f.ker.prod ⊥ ≤ f.graph from fun x => by simp +contextual [Lin.Map.mem_graph])
  have b := m.deg_eq
  have z (X : L.Sub ι) : vol 0 X = 0 := vol_zero X
  simp only [deg, vol_prod, z, vol_bot, ht_top, rk_prod, rk_bot, Lin.Map.rk_graph, ← f.rk_ker_add_range] at a b
  linarith

namespace Polys
variable (Φ : Polys τ P ϱ l) (F : Frame W (area τ)) (Γ : Grid) {n : Ideal FldInt} (k : Letters.Level n)

abbrev mat (i) : Matrix (Σ t, Γ.tile k P (τ.N i) t) (triangle (P.s * τ.N i) (P.w * τ.N i)) FldInt := .of fun a => Φ.f i a.2.1

theorem mat_le (s : Γ.side ≤ ϱ) : ∀ᶠ i in τ.𝒰, ∀ a m, ‖toArch (Φ.mat Γ k i a m)‖ ≤ Real.exp (l * τ.N i) :=
  Φ.small.mono fun _ H a m => H m _ (((Γ.mem_tile k).1 a.2.2).1.norm_le.trans (mul_le_mul_of_nonneg_left s Adele.cellSize_pos.le))

variable [Basics] [Letters.Clear n]

abbrev eval := F.op (triSpace τ P) (.pi (Γ.space τ k P)) (cast (Φ.mat Γ k))

def low (φ : Spec L K) := (φ (Φ.eval F Γ k).graph).map .snd

variable {Γ} (s : Γ.side ≤ ϱ)
include s

variable {F} in
theorem low_eq (M : Window F φ) : Φ.low F Γ k φ = (M.eval (triSpace τ P) (Γ.space τ k P) Φ.f).range := by
  have s : Small (Φ.mat Γ k) := ⟨l, Φ.pos, Φ.mat_le Γ k s⟩
  have g := M.reduces (triSpace τ P) (.pi (Γ.space τ k P)) s
  generalize M.op (triSpace τ P) (.pi (Γ.space τ k P)) _ = u at g
  rw [low, ← range_eq g]
  refine congrArg _ (DFunLike.ext _ _ fun x => funext fun ⟨t, j⟩ => ?_)
  have := (Reduces.mat (.pull (t, ·))).comp g
  simp only [F.op_to_pi _ _ (s.adm W), Mat.pull_app, Lin.Map.tuple_apply, Window.eval] at this ⊢
  exact congrFun₂ (this.unique (M.reduces _ _ (s.imp fun _ h => ⟨h.1, h.2.mono fun _ h a => h ⟨t, a⟩⟩))) x j

variable {F} in
theorem rk_low_le (M : Window F φ) {Γ₀ : Grid} (s₀ : Γ₀.side ≤ Γ.side) : rk (Φ.low F Γ₀ k φ) ≤ rk (Φ.low F Γ k φ) := by
  rw [Φ.low_eq k s M, Φ.low_eq k (s₀.trans s) M]
  suffices (M.eval (triSpace τ P) (Γ.space τ k P) Φ.f).ker ≤ (M.eval (triSpace τ P) (Γ₀.space τ k P) Φ.f).ker by
    have e (Γ : Grid) := (M.eval (triSpace τ P) (Γ.space τ k P) Φ.f).rk_ker_add_range
    linarith [e Γ, e Γ₀, rk_mono this]
  intro x
  simp only [M.mem_ker_eval]
  refine fun m t => M.mem_of_rows _ _ _ _ (Class.bot _) m (.of_forall fun i p _ a => ?_)
  have c := ((Γ₀.mem_tile k).1 a.2).1
  have := Γ₀.mesh_pos
  obtain ⟨u, m⟩ := Γ.exists_in fun j => ⟨le_trans (by positivity) (c j).1, (c j).2.trans_le (by
    grw [← s₀, ← Γ₀.n_mul, ← add_one_mul]; gcongr; exact mod_cast (t.1 j).2)⟩
  exact Submodule.subset_span ⟨⟨(u, _), a, (Γ.mem_tile k).2 ⟨m, rfl, Φ.top.ge trivial⟩⟩, rfl⟩

variable [Heights]

theorem pascal_eq : Γ.pascal F k P = (Φ.eval F Γ k).range :=
  Grid.Spans.pascal_eq F ⟨⟨_, inferInstance, Φ.int.mono fun _ h m => (h m).on le_rfl⟩, (size_cast W (Φ.mat_le Γ k s)).adm, Φ.le⟩ _

theorem map_graph : (Φ.eval F Γ k).graph.map .snd = Γ.pascal F k P := by ext; rw [mem_map_snd, Φ.pascal_eq F k s]; simp

theorem low_le : Φ.low F Γ k φ ≤ φ (Γ.pascal F k P) := Φ.map_graph F k s ▸ φ.map_le ..

theorem ht_eval_le : Bdl (Φ.eval F Γ k).graph ∧ ht (Φ.eval F Γ k).graph ≤ l * (P.s * P.w) := by
  have m : (Φ.eval F Γ k).Mor 0 fun _ => l • W.infty := F.mor _ _ (size_cast W (Φ.mat_le Γ k s))
  refine ⟨m.bundle_graph₃, (ht_graph_le m (posDiv_infty W Φ.pos).nonneg).trans ?_⟩
  rw [map_smul, W.degree_infty, smul_eq_mul, mul_one, ← Φ.pascal_eq F k s]
  exact mul_le_mul_of_nonneg_left ((Γ.rk_pascal_le F k P).trans (half_le_self (by positivity))) Φ.pos.le

end Polys
end RankTwoForms.Planes.Bounded
