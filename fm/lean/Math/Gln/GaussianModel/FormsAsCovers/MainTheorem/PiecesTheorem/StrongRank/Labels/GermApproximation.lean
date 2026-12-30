import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Labels.DyadicRates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SubmoduleFromGerm

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology
open Fibres.Finer.FibreRefinement (IsLeg)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h z z' w : Deg H}

theorem vol_legs (three : 2 < d) (x : IsLeg X z.1) (y : IsLeg X z'.1) : X.vol (z + z').1 ≤ 0 := by
  obtain ⟨B, B0, area⟩ := Fibres.Finer.FibreRefinement.exists_area (a := (0 : Deg H)) x y .zero (Summit.Free.sheaf X.self one_pos H)
  have cv : Cvx (z + z').1 := x.isConvex.add y.isConvex
  refine not_lt.1 fun pos => ?_
  obtain ⟨n, one, large⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_id.atTop_mul_const pos).eventually_gt_atTop (4 * B)))).exists
  have e : 0 + (n • z + n • z') = (n : ℝ) • (z + z') := by module
  have k := ((Summit.Free.dim_module (a := 0 + (n • z + n • z')) (by rw [e]; exact cv.const_mul n.cast_nonneg)).trans (one_mul _)).ge.trans (area n n)
  grw [e, Submodule.coe_smul, X.vol_smul cv n.cast_nonneg, ← pow_le_pow_right₀ one (show 3 ≤ d from three), ← pow_two, show (n + 1 : ℝ) ≤ 2 * n by linarith only [one]] at k
  rw [id] at large; linarith only [k, mul_lt_mul_of_pos_right large (show (0 : ℝ) < n ^ 2 by positivity)]

theorem isBase_of (am : Transport.IsAmple (Y.all.rich H) h) (pos : 0 < X.vol h) (cv : Cvx w.1) (flat : X.vol w ≤ 0) : IsBase (d := d) h w := by
  obtain ⟨n, n0, -, le⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_div_const (Nat.cast_pos.2 (NeZero.pos d))).eventually (am.eventually w))).exists
  have d0 := NeZero.pos d
  refine ⟨cv, ⟨n, n0, ?_⟩, fun {U} k => by_contra fun none => ?_⟩
  · rw [show h - (d / n : ℝ) • w = (d / n : ℝ) • ((n / d : ℝ) • h - w) by match_scalars <;> field_simp]; exact Grand.Limit.IsConvex.const_mul le (by positivity)
  exact ((Model.Effective.vol_le ((Model.Effective.of_convex (X := X) k).mono fun p => le_sub_iff_add_le.2 (not_lt.1 fun l => none ⟨p, l⟩)) am.nef cv).trans flat).not_gt pos

variable {F Ω ρ : Type} [OpField F] [OpField Ω] [Fintype ρ] [DecidableEq ρ] [Consts Y.C F] [Serves Y.C F] {Ξ : Yoneda.Exchange Y.C F} {T : Yoneda.NearSectionPair H Ξ}
  {φ : F →ₒ Ω} {Γ : Yoneda.Standard Ξ φ T.reserved} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Yoneda.Sites T A} {M : Y.Mod H} {R : Products.GradedSubmodules M} {V : Wide Y H}
  [∀ a, IsLat Y.flat.C (V.obj a)] {K : ∀ a, Submodule Y.flat.Cᵐᵒᵖ (V.obj a)} {L : Lim M V} {E : Ends.Term Y H} {l : ρ → ℕ} {o g : Deg H}
  {σ : Yoneda.Scaled (Y := Y) (Products.GradedSubmodules.quot R) N o (l · • E.h)} [Yoneda.IsChain Y (l · • E.h)] {m γ μ η : ℝ} {W : E.Twists σ m} {U : A.L.Sub Unit} {model}

theorem Term.Twists.Pinned.near_model (G : W.Pinned K Γ U γ model) (big : X.IsBig H) (taut : Model.Over.IsTaut M) (fills : ∀ a, L.Fills (R.1 a) (K a)) (reg : Model.Over.IsRegular M)
    (three : 2 < d) (am : Transport.IsAmple (Y.all.rich H) E.h) (pos : 0 < X.vol E.h) (x : IsLeg X z.1) (y : IsLeg X z'.1) (start : Cvx g.1) (eq : ∀ i, E.g i = g + 2 ^ i • (z + z'))
    (unit : 0 < μ ∧ ∀ i, E.μ i = 4 ^ i * μ) (m0 : 0 < m) (lt : E.C * (G.r E.q - E.l * G.r 0 + (E.C * E.ε + 2 * E.δ) * m) < η * m) :
    ∀ᶠ j in atTop, ∀ a ∈ Finset.Iic E.q, ∀ᶠ i in atTop, gap (G.germ K (E.g j) (E.g i + a • E.h)) (model i a) ≤ η * E.μ i := by
  obtain ⟨s, s₁, s₂⟩ := exists_between lt
  obtain ⟨t, t₁, t₂⟩ := exists_between s₂
  have ⟨δ, δ0, round⟩ := am
  have near := G.toGood.germ_near big taut fills (Yoneda.isFed reg) am.nef (fun a b k => L.isDense taut big δ0 (by rw [← sub_add_sub_cancel (b - a) E.h]; exact k.add round)) start eq
    (fun i u m => have k : IsLeg X (2 ^ i • u).1 := by obtain rfl | rfl := List.mem_pair.1 m; exacts [x.nsmul _, y.nsmul _]
      ⟨k.isConvex, k.divides Y⟩)
    (fun n => by rw [smul_add]; exact isBase_of am pos ((x.nsmul n).isConvex.add (y.nsmul n).isConvex) (vol_legs three (x.nsmul n) (y.nsmul n))) unit (G.isSystem (isWide big taut fills σ))
    (fun _ m => G.few.2 (.inl m)) G.span
  refine (eventually_all_finset _).2 fun a le => (near a _ (sub_pos.2 t₁)).mono fun j near => ?_
  filter_upwards [near, G.near s s₁, (W.unit.const_mul η).eventually_const_le t₂, W.unit.eventually_const_lt m0] with i ⟨zero, near⟩ close large pos
  replace pos : 0 < W.weight i := pos_of_mul_pos_left pos (by rw [unit.2]; have := unit.1; positivity)
  replace close := close a (Finset.mem_Iic.1 le)
  have key {c} {A B C : Submodule Y.flat.Cᵐᵒᵖ (V.obj c)} (e : Rk A B = 0) : gap A C ≤ (Rk B A).toReal + gap B C := by
    change Products.xs A C + Products.xs C A ≤ Products.xs B A + (Products.xs B C + Products.xs C B)
    linarith only [Products.relLength_triangle₂ A B C, Products.relLength_triangle₂ C B A, show Products.xs A B = 0 from congrArg ENNReal.toReal e]
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_left (key zero) pos.le).trans (by linarith! only [near, close, large])) pos

end FormsAsCovers.Summit.Prime.Ends
