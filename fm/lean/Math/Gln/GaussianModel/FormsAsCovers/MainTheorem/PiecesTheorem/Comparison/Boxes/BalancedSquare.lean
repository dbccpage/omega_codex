import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.PolynomialCountKey
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.FactorFlows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.IntegralProducts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal
open Grand.Volume (Exact)
open OpHom (ofFEmb)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {𝓣 : F.Two} {S : Set (Op F.lin)} {K R : Type} [OpField K] [OpField R] [Consts K R]
  (c : Change (Op F.sqConsts.lin) (Op F.Sq) K R)

theorem const_leg (a : Op F.sqConsts.lin) : F.leg₂.range (emb _ (Op F.Sq) a).graph := by
  obtain ⟨C, e⟩ := (SitedFieldEmbedding.range_apply F.sqConst).1 ((Volume.const_iff F.sqConsts).2 ⟨a, rfl⟩)
  exact (SitedFieldEmbedding.range_apply _).2 ⟨F.const C, .trans (by simp) e⟩

theorem eventually_thin_norm_flowed_ge {C : FormsAsCovers.Near.Cells (Op F.sqConsts.lin) (Op F.Sq) ℝ} (rich : C.ShareGeRelativeRank) (N t) {η} (p : 0 < η) : ∀ᶠ i in C.thin, ∀ z,
    (‖c.j (C.V t) * z‖ - η) * ‖c.j (C.p i)‖ ≤ ‖c.j (C.V t)‖ * ‖flowed c N (C.e i) * emb K R (c.j (C.V t) * z)‖ := (rich t η p).mono fun i h z => by
  have idem := C.idem_V t
  generalize C.V t = V at *; generalize C.e i = e at *; generalize C.p i = P at *
  refine le_of_forall_pos_le_add fun ε q => ?_
  classical
  obtain ⟨b, large, k⟩ := c.shadow (c.j V * z) {ofFEmb (F.flows (time L N) (time L N)) (e * emb _ _ V), emb _ _ (1 - V)} _ (div_pos q three_pos)
  have x := k _ (Finset.mem_insert_self ..)
  have y := k _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [c.const, ← map_mul, ← map_mul, ← mul_assoc, ← map_mul, one_sub_mul V V, idem, sub_self, map_zero, zero_mul, map_zero, norm_zero, OpHom.rank_map, one_sub_mul] at y
  change _ ≤ ‖flowed c N _ * _‖ + _ at x
  rw [← flows_emb (time L N) (time L N) b, ← map_mul, OpHom.rank_map, mul_assoc, ← map_mul, map_mul (flowed c N), flowed_emb, mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, idem] at x
  rw [c.j.rank_map, c.j.rank_map]
  nlinarith [h b, norm_sub_norm_le b (V * b), norm_nonneg V, norm_nonneg P, Laurent.rank_le_one V, Laurent.rank_le_one P]

private theorem arith {v : ℝ × ℝ} {m δ η p q n w a b N : ℝ} (x : 0 < v.1) (y : 0 < v.2) (m0 : 0 < m) (δ0 : 0 < δ) (p0 : 0 < p) (q0 : 0 < q) (n0 : 0 ≤ n) (floor : 1 - p ≤ n * p)
    (tiny : p ≤ δ / (v.2 + 2 * δ)) (small : (weight m v + 2 / m) * δ < η) (both : (w - δ) * (p * q) ≤ v.1 * v.2 * a) (first : (w - δ) * p ≤ v.1 * b)
    (key : n * (a + q / m * b) - q / m * (v.2 + δ) ≤ n * N) : p * q * weight m v * w - p * q * (v.2 / m + η) ≤ N := by
  rw [le_div_iff₀ (by positivity)] at tiny
  have le : v.2 + δ ≤ n * p * (v.2 + 2 * δ) := by nlinarith
  replace n0 : 0 < n := n0.lt_of_ne fun e => by subst e; linarith
  rw [← div_le_iff₀' (by positivity)] at both first
  refine le_of_mul_le_mul_left (le_trans ?_ key) n0
  grw [← both, ← first, le, ← small.le]; unfold weight; exact le_of_eq (by field_simp; ring)

variable [Closed.IsCover F] {L₂ Ω : Lin} [World L₂] [Sheaves L₂] [Places L₂] [Tensor Ω] [Complete Ω] [Products Ω] {𝓡 : Integers.Realisation (absolute L) L₂} {k : SubField Ω}
  [Exact k] {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} {H : ContainsCurveConstants 𝓡 k σ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {z : Zone (Weil L) G}
  {ρ : (H.banded z).ring →+* Op Ω} {μ : ℝ}

variable (k σ) in
structure IsLegSwappedEmbedding (r : Fin 2 → ℚ) (ψ : R →+* Op Ω) : Prop where
  pos (j) : 0 < r j
  const (a : K) : k (ψ (emb K R a)).graph
  same (s : Op F.Sq) : ψ (c.hom s) = ofFEmb ((σ.comp (Closed.toClosure F)).comp (turn F (.log (r 0)) (.log (r 1)))) s

namespace IsLegSwappedEmbedding
variable {c} {ψ : R →+* Op Ω} {r : Fin 2 → ℚ} (E : IsLegSwappedEmbedding c k σ r ψ) (ρ)

theorem _root_.FormsAsCovers.Summit.Prime.ContainsCurveConstants.fast_mem {x : Op Ω} (m : H.doubled.plane.B x.graph) : x ∈ (H.banded z).ring :=
  (Doubled.mem_ring (D := H.doubled) (le := le_rfl)).2 fun u _ => ⟨x, (H.doubled.extends_val u).fast m⟩

theorem _root_.FormsAsCovers.Summit.Prime.ContainsCurveConstants.slow_mem {x : Op Ω} {b} (m : (σ.comp (Closed.leg _ b)).range x.graph) : x ∈ (H.banded z).ring :=
  let ⟨y, e⟩ := (range_graph_iff _).1 m; e ▸ H.leg_mem z b y

theorem _root_.FormsAsCovers.Summit.Prime.ContainsCurveConstants.rank_le (x) : ‖ρ x‖ ≤ ‖x.1‖ := by
  obtain ⟨a, u, _, l, e⟩ := (H.banded z).exists_columns x.1
  let j := (emb (Op k.lin) (Op Ω)).toRingHom.codRestrict (H.banded z).ring fun a => H.fast_mem (SubField.sup_left ((Volume.const_iff k).2 ⟨a, rfl⟩))
  refine le_trans ?_ ((norm_hom (ρ.comp j) a).trans_le l.le)
  rw [← show x * j a * u = x from Subtype.ext e, map_mul, map_mul]; exact (Laurent.rank_mul_le_left ..).trans (Laurent.rank_mul_le_right ..)

abbrev boxed : Boxed K R := ⟨(H.banded z).ring.comap ψ, fun a => H.fast_mem (SubField.sup_left (E.const a)), Op Ω, ρ.comp (ψ.restrict _ _ fun _ => id),
  fun x => (ContainsCurveConstants.rank_le ρ _).trans_eq (norm_hom ψ x.1)⟩

theorem vanishes {a : R} {q g h : (H.banded z).ring} (e : ψ a * g = h) (one : q * g - h = 1) (small : ‖ρ h‖ ≤ μ) : (E.boxed ρ).Vanishes a μ := fun {α ι} _ _ A T => by
  let Q : Boxed (Op k.lin) (Op Ω) := ⟨(H.banded z).ring, fun a => H.fast_mem (SubField.sup_left ((Volume.const_iff k).2 ⟨a, rfl⟩)), Op Ω, ρ, ContainsCurveConstants.rank_le ρ⟩
  let j : (E.boxed ρ).ring →+* (H.banded z).ring := ψ.restrict _ _ fun _ => id
  have eq : h.1 * (q - ψ a) = ψ a := by rw [← e, mul_assoc, mul_eq_one_comm.1 (show (q - ψ a) * g = 1 by rw [sub_mul, e]; exact congrArg Subtype.val one), mul_one]
  have key := (Q.rk_le (A.map j - h • (q • T.map j - A.map j))).trans (le_trans (le_of_eq (congrArg _ (Matrix.ext fun i l => by
    change ψ (A i l).1 - h.1 * (q.1 * ψ (T i l).1 - ψ (A i l).1) = (1 + h.1) * ψ ((A i l).1 - a * (T i l).1)
    rw [map_sub, map_mul]; linear_combination (norm := noncomm_ring) -(eq * ψ (T i l).1))))
      ((rk_smul_le (1 + h.1) ((A.map (Subring.subtype _) - a • T.map (Subring.subtype _)).map ψ)).1.trans (Mx.rk_map (φ := ψ) (norm_hom ψ) _).le))
  grw [← key, ← small, ← (rk_smul_le (ρ h) ((q • T.map j - A.map j).map ρ)).2, ← Mx.rk_add_le]
  exact le_of_eq (congrArg _ (Matrix.ext fun i l => show ρ (j _) = ρ (j _ - h * _) + ρ h * ρ _ by rw [map_sub, map_mul]; exact (sub_add_cancel ..).symm))

set_option maxHeartbeats 600000 in
theorem isBalanced [Serves K R] {B : Diagonal.Base 𝓣 S} (bal : H.Balances ρ B μ) (pos : 0 < μ) : (thin c B).IsBalanced (E.boxed ρ) (μ / r 1) := by
  have r0 := E.pos 1; have := scale_pos (L := L)
  have eq (N : ℕ) (s) : ψ (flowed c N s) = ofFEmb ((turned F σ).comp (F.flows (.log (r 0) + time L N) (.log ((r 1 * (N + 1) : ℚ) / scale L)))) s := (E.same _).trans <| by
    rw [Rat.cast_mul, mul_div_assoc, Real.log_mul (by positivity) (by positivity)]; exact Op.graph_inj.1 (by simp [time])
  have eq₂ (N : ℕ) {s : Op F.Sq} (m : F.leg₂.range s.graph) : ψ (flowed c N s) = ofFEmb ((turned F σ).comp (F.flows 0 (.log ((r 1 * (N + 1) : ℚ) / scale L)))) s :=
    let ⟨_, e⟩ := (SitedFieldEmbedding.range_apply _).1 m; (eq N s).trans (Op.graph_inj.1 (by simp [← e]))
  have leg {τ X} {P : Polys F τ X} (b) (O : Ops F.sqConsts (P.on (Closed.leg F b)) τ) (N i) : (σ.comp (Closed.leg _ !b)).range (ψ (flowed c N (O.e i))).graph := by
    obtain ⟨A, e⟩ := (SitedFieldEmbedding.range_apply (Closed.leg F b)).1 (Closed.graph_idem (O.idem_e i) ((SitedFieldEmbedding.range_apply _).2 ⟨P.J.K i 0, (O.ker_e i).symm⟩)
      ((SitedFieldEmbedding.range_apply _).2 ⟨P.J.V ((P.on (Closed.leg F b)).μ i), (O.range_e i).symm⟩))
    refine (SitedFieldEmbedding.range_apply _).2 ⟨Closed.intoClosure F (F.flow (cond b (.log (r 0) + time L N) (.log ((r 1 * (N + 1) : ℚ) / scale L))) A), (congrArg (σ ·) (Closed.toClosure_leg ..).symm).trans ?_⟩
    rw [eq, graph_ofFEmb, ← e]; cases b <;> simp [Closed.leg]
  have fast (N i) : H.doubled.plane.B (ψ (flowed c N (B.O₁.e i))).graph := let ⟨_, e⟩ := (SitedFieldEmbedding.range_apply _).1 (leg true B.O₁ N i)
    SubField.sup_right ((SitedFieldEmbedding.range_apply _).2 ⟨_, (H.leg_eq_closed_leg false _).trans e⟩)
  let e₁ (N i) : (E.boxed ρ).ring := ⟨_, H.fast_mem (fast N i)⟩
  let e₂ (N i) : (E.boxed ρ).ring := ⟨flowed c N (B.O₂.e i), H.slow_mem (leg false B.O₂ N i)⟩
  have pad (N i) : (thin c B).pad N i = (e₂ N i.2).1 * (e₁ N i.1).1 := .trans (congrArg (flowed c N)
    (Apart.commute ⟨_, B.O₁.lies_e _, (B.O₂.lies_e _).mono (B.disjoint.mono Set.subset_union_left Set.subset_union_left).subset_compl_left⟩).eq) (map_mul ..)
  refine ⟨fun N i => pad N i ▸ mul_mem (e₂ ..).2 (e₁ ..).2, fun N v η x y l p => ?_⟩
  obtain ⟨m, m0, em⟩ : ∃ m > 0, μ / r 1 / (N + 1) = m := ⟨_, by positivity, rfl⟩
  specialize bal (r 1 * (N + 1)) (by positivity)
  rw [show μ / (r 1 * (N + 1) : ℚ) = m by rw [← em, div_div]; simp] at bal
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (weight m v + 2 / m)
  have one : v ≤ 1 := l.trans (by norm_num [Prod.le_def])
  filter_upwards [(thin c B).rich N v δ δ0, (eventually_thin_norm_flowed_ge c B.first.seed.rich N v.1 δ0).prod_inl _, (B.first.tiny (show 0 < δ / (v.2 + 2 * δ) by positivity)).prod_inl _,
    (bal v.2 ⟨y, l.2.trans_lt (by norm_num)⟩ δ δ0).prod_inr _] with i both first tiny slow w fix
  have off : B.σ₁.S ⊆ B.σ₂.Sᶜ := (B.disjoint.mono Set.subset_union_left Set.subset_union_left).subset_compl_right
  have comm : Commute (c.j (B.O₂.V v.2)) (c.j (B.O₁.V v.1)) := (Apart.commute ⟨_, B.O₂.lies_V _, (B.O₁.lies_V _).mono off⟩).map c.j
  have fix' : c.j (B.O₁.V v.1) * (c.j (B.O₂.V v.2) * w) = w := by rwa [← mul_assoc, ← map_mul]
  have f₁ : c.j (B.O₁.V v.1) * w = w := by rw [← fix', ← mul_assoc, ← map_mul, B.O₁.idem_V]
  have f₂ : c.j (B.O₂.V v.2) * w = w := by rw [← fix', comm.left_comm, ← mul_assoc (c.j (B.O₂.V _)), ← map_mul, B.O₂.idem_V]
  have p₁ := B.first.pos i.1; have p₂ := B.second.pos i.2; have floor := Thin.floor_mul p₁
  have : Exact H.doubled.plane.B := (fun (D : Doubled Ω 𝓡.curve) (_ : Exact D.k) => (inferInstance : Exact D.plane.B)) _ ‹Exact k›
  have mem {x : Op Ω} := Volume.const_iff H.doubled.plane.B (x := x)
  have key := (E.boxed ρ).le_scaled (e := e₂ N i.2) (x := e₁ N i.1 * (E.boxed ρ).const w) (V := c.j (B.O₂.V v.2)) (p := c.j (B.O₁.cells.p i.1)) (n := ⌊‖B.O₁.cells.p i.1‖⁻¹⌋₊)
    (𝔅 := (emb (Op H.doubled.plane.B.lin) (Op Ω)).toRingHom.range.comap (ψ.comp (Subring.subtype _))) B.σ₂.countable ((flowed c N).lies_iff.2 (B.O₂.lies_e _))
    (c.j.lies_iff.2 (B.O₂.lies_V _)) (c.j.lies_iff.2 ((B.O₁.lies_V _).mono off)) (by rw [← map_mul, B.O₁.cells.idem_p]) (fun a => mem.1 (SubField.sup_left (E.const a)))
    (show 0 ≤ ‖B.O₂.cells.p i.2‖ / m by positivity) (b := ‖B.O₂.cells.p i.2‖ / m * (v.2 + δ))
    (fun x m e => le_trans (by rw [← norm_hom ψ, ← norm_hom ψ x.1, map_mul]) <| (congrArg (‖ρ ·‖) (map_mul (ψ.restrict _ _ fun _ => id) (e₂ N i.2) x)).trans_ge <|
    slow ⟨_, (e₂ N i.2).2⟩ ⟨_, x.2⟩ (eq₂ N (Closed.graph_idem (B.O₂.idem_e _) ((SitedFieldEmbedding.range_apply _).2 ⟨_, (B.O₂.ker_e _).symm⟩)
      ((SitedFieldEmbedding.range_apply _).2 ⟨_, (B.O₂.range_e _).symm⟩))) (mem.2 m) (by
      rw [← eq₂ N (const_leg _), flowed_emb]; exact (map_mul ψ ..).symm.trans (congrArg (ψ ·.1) e))) (mul_mem (mem.1 (fast N i.1)) (mem.1 (SubField.sup_left (E.const w))))
    (Subtype.ext (((Apart.commute ⟨_, (emb K R).lies_iff.2 (c.j.lies_iff.2 (B.O₂.lies_V _)), (flowed c N).lies_iff.2 ((B.O₁.lies_e _).mono off)⟩).left_comm _).trans
      (congrArg (_ * ·) ((map_mul (emb K R) ..).symm.trans (congrArg _ f₂)))))
    ((mul_assoc ..).symm.trans (congrArg (· * _) (by rw [← flowed_emb c N]; exact (map_mul ..).symm.trans (congrArg (flowed c N) (B.first.target _))))) (c.j.rank_map _ ▸ floor.2)
  replace both : (‖w‖ - δ) * ‖(thin c B).p i‖ ≤ v.1 * v.2 * ‖(e₂ N i.2).1 * (e₁ N i.1 * (E.boxed ρ).const w).1‖ := by
    have : _ ≤ ‖(thin c B).V v‖ * ‖(thin c B).pad N i * emb K R ((thin c B).V v * w)‖ := both w
    rwa [fix, (thin c B).rank one, area, max_eq_left x.le, max_eq_left y.le, pad, mul_assoc (e₂ ..).1] at this
  replace first : (‖w‖ - δ) * ‖B.O₁.cells.p i.1‖ ≤ v.1 * ‖(e₁ N i.1 * (E.boxed ρ).const w).1‖ := by
    have := first w
    rwa [f₁, c.j.rank_map, c.j.rank_map, show ‖B.O₁.cells.V v.1‖ = v.1 from ((emb _ (Op F.Sq)).rank_map _).symm.trans ((congrArg rk (B.O₁.range_V v.1)).trans
      (((B.P₁.valid_on (a := F.leg₁)).rk_V v.1).trans (by rw [min_eq_left (show v.1 ≤ 1 from one.1), max_eq_left x.le])))] at this
  have size : ‖(thin c B).p i‖ = ‖B.O₁.cells.p i.1‖ * ‖B.O₂.cells.p i.2‖ := (c.j.rank_map _).trans (Apart.rank_mul (.symm ⟨_, B.O₂.lies_V _, (B.O₁.lies_V _).mono off⟩))
  rw [show (⟨(thin c B).pad N i, _⟩ : (E.boxed ρ).ring) = e₂ N i.2 * e₁ N i.1 from Subtype.ext (pad N i), mul_assoc (e₂ ..), size, em]
  rw [size] at both
  exact arith x y m0 δ0 p₁ p₂ (Nat.cast_nonneg _) floor.1 tiny small both first key

end IsLegSwappedEmbedding
end FormsAsCovers.Summit.Prime.Yoneda
