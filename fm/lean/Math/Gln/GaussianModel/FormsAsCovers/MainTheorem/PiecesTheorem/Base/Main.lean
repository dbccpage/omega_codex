import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.DeepBoxRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.ClosedConstants
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.BoundedSequenceFields
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.UltraproductOperators
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Laurent Maass Lin.Sub Filter Topology Powers Closed
open Grand (Arith thetaCode intClosure intField)
open Grand.Volume (Exact)
open FormsAsCovers.Bound.Base (value has_value)
variable (L : Lin) [World L] [Arith L]

def Weil : GaussianFoundations.Flow := (exists_absolute L).choose

def absolute : Integers.Cover (thetaCode L) (Weil L) :=
  have h : ∃ act le theta faithful fixed, (⟨⟨intClosure L, act, le, theta⟩, faithful, fixed⟩ : Integers.Cover (thetaCode L) (Weil L)).field = intClosure L := by
    obtain ⟨⟨⟨F, a, b, c⟩, d, f⟩, -, e⟩ := (exists_absolute L).choose_spec
    obtain rfl : F = intClosure L := congrArg (·.field) e
    exact ⟨a, b, c, d, f, rfl⟩
  ⟨⟨_, _, _, _⟩, h.choose_spec.choose_spec.choose_spec.choose, h.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩

theorem of_absolute : CoverField.of (absolute L) = .closure L := rfl

def smallest : CoverField L := ⟨intField L, le_rfl, (CoverField.closure L).int_le, fun t _ h => Grand.intField_frob h t⟩

def Zone.plain {Z : GaussianFoundations.Flow} {f : ℝ → ℝ} (p : IsProfile (f ∘ Z.pos)) (c : Continuous f) (m : Rules.mass (f ∘ Z.pos) = 1) : Zone Z (Z.ker × Z.ker) :=
  have flat (g : Z.ker) : Z.pos g = 0 := by simpa using g.2
  ⟨_, p, c.comp Z.continuous_pos, m, fun b => .comp ⟨Z.ker.subtype, continuous_subtype_val⟩ (cond b (.fst ..) (.snd ..)), fun _ _ => flat _,
    fun g σ => congrArg f (show Z.pos (g.1 * σ * (g.2 : Z)⁻¹) = _ by simp [flat])⟩

instance (Z : GaussianFoundations.Flow) : Nonempty (Zone Z (Z.ker × Z.ker)) := by
  have c : Continuous fun σ : Z => max (1 - |Z.pos σ|) 0 := by fun_prop
  have s : HasCompactSupport fun σ : Z => max (1 - |Z.pos σ|) 0 :=
    .intro (Z.isCompact_preimage_pos (isCompact_Icc (a := -1) (b := 1))) fun σ n => by rw [Set.mem_preimage, Set.mem_Icc, ← abs_le] at n; simp; linarith
  have p : IsProfile _ := ⟨fun _ => le_max_right .., c.integrable_of_hasCompactSupport s, s⟩
  have pos := Rules.mass_pos (z := 1) p c (by simp)
  exact ⟨.plain (f := fun t => _ * max (1 - |t|) 0) (p.smul (inv_pos.2 pos).le) (by fun_prop) (Rules.mass_smul.trans (inv_mul_cancel₀ pos.ne'))⟩

theorem value_graph_le {Ω : Lin} [Tensor Ω] {x g q g' q' : Op Ω} {φ : Spec Ω Ω} (a : Bound.Base.Has φ q q') (b : Bound.Base.Has φ g g') (e : g * (q - x) = 1) :
    (φ x.graph).map .fst ≤ g'.range ∧ (φ x.graph).map .snd ≤ (q' * g' - 1).range := by
  have eq {w} (m : w ∈ φ x.graph) : g' (q' (w (.inl ())) - w (.inr ())) = w (.inl ()) := by
    have := Bound.Base.transfer (X := x.graph) (Y := ⊥) (x := Sum.elim (fun _ : Unit => g * q - 1) fun _ : Unit => g) (x' := Sum.elim (fun _ => g' * q' - 1) fun _ => g')
      (Sum.rec (fun _ => (b.mul a).sub Bound.Base.has_one) fun _ => b) 1 (.fst - .snd) (fun u k => by
        simpa [funext_iff, Unique.forall_iff, ← mem_graph_iff.1 k, sub_eq_iff_eq_add, add_comm] using congr($e (u (.inl ())))) m
    simpa [funext_iff, Unique.forall_iff, sub_eq_iff_eq_add, add_comm] using this
  exact ⟨Lin.Sub.map_le_iff.2 fun _ m => Op.mem_range.2 ⟨_, (eq m).trans (by simp)⟩,
    Lin.Sub.map_le_iff.2 fun w m => Op.mem_range.2 ⟨q' (w (.inl ())) - w (.inr ()), by rw [Op.sub_apply, Op.mul_apply, eq m]; simp⟩⟩

namespace ContainsCurveConstants
variable {L} {L' Ω : Lin} [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] {R : Realisation (absolute L) L'} {k : SubField Ω}
  {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω} (H : ContainsCurveConstants R k σ) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (z : Zone (Weil L) G)
include H

theorem isGeneric : Closed.IsGeneric k σ := H.generic

def galExt : GalExt (square (smallest L) k σ) (k ⊔ σ.range) ((Weil L).ker × (Weil L).ker) := (H.isGeneric.exists_galExt (F := smallest L) (absolute L).galExt).choose

theorem galExt_leg {ι : Type} [Finite ι] (g b) (A : (CoverField.closure L).lin.Sub ι) :
    H.galExt g (σ (Closed.leg _ b A)) = σ (Closed.leg _ b ((absolute L).galExt.action (cond b g.1 g.2) A)) :=
  have h := (H.isGeneric.exists_galExt (F := smallest L) (absolute L).galExt).choose_spec g A
  b.rec h.2 h.1

def action : Action G Ω :=
  let π (b) : G →* (Weil L).ker := (z.π b).toMonoidHom.codRestrict _ fun g => by simpa using z.flat b g
  have all {ι : Type} [Finite ι] (X : Ω.Sub ι) : (k ⊔ σ.range) X := H.gen.ge trivial
  { toFun g := (H.galExt ((π true).prod (π false) g)).after (.id Ω) fun _ _ => all
    one_apply X := by rw [_root_.map_one]; exact H.galExt.one_apply (all X)
    mul_apply g h X := by rw [map_mul]; exact H.galExt.mul_apply _ _ (all X)
    continuous X := (H.galExt.continuous (all X)).comp (((z.π true).continuous.subtype_mk _).prodMk ((z.π false).continuous.subtype_mk _)) }

variable [Products Ω] [Exact k]

def banded : Banded k z.Space G :=
  have fix (g) : k ≤ .equalizer (H.action z g) (.id Ω) := fun _ _ _ x => (H.galExt.fixed_iff.1 (SubField.sup_left x)).2 _
  H.doubled.banded z (H.action z) fix fun g _ _ b => H.translates (fix g) fun _ _ A =>
    ⟨_, And.symm ⟨H.galExt_leg _ b A, by refine .trans ?_ ((absolute L).galExt.incl_action _ A).symm; cases b <;> rfl⟩⟩

theorem leg_mem (b) (x : Op (CoverField.closure L).lin) : x.map (σ.comp (Closed.leg _ b)).toHom ∈ (H.banded z).ring :=
  Set.mem_of_eq_of_mem (Op.graph_inj.1 (((Op.graph_map ..).trans (H.leg_eq_closed_leg b x.graph).symm).trans ((Op.graph_map ..).trans (congrArg _ (Op.graph_map ..))).symm))
    (H.doubled.leg_mem z le_rfl b (Op.map (old R).toHom x))

theorem norm_le {T ε} (t : 0 < T) (e : 0 < ε) (x : (H.banded z).ring) (h : H.isGeneric.Small T ε x.1.graph) (m : ℕ) :
    ‖x.1‖ ≤ ‖((H.banded z).box m).ρ x‖ + 6 * ε + 2 * T / (m + 1) := by
  let b : z.OddSiteBox R.curve m := Classical.ofNonempty
  have := H.rk_map_le b .snd t e h
  rw [has_value (b.integral _ (H.doubled.integral le_rfl b x)), b.width, Nat.card_unique, Nat.cast_one, one_mul, Nat.cast_succ] at this
  exact this.trans_eq (congrArg (· + _ + _) (rank_smul b.g (value (b.val H.doubled) x.1)).symm)

theorem exists_fraction {T ε x} (t : 0 < T) (e : 0 < ε) (h : H.isGeneric.Small T ε (Op.graph x)) : ∃ g h : (H.banded z).ring, x * g = h ∧
    ∀ m : ℕ, 1 ≤ ‖((H.banded z).box m).ρ g‖ + 6 * ε + 2 * T / (m + 1) ∧ ‖x‖ ≤ ‖((H.banded z).box m).ρ h‖ + 6 * ε + 2 * T / (m + 1) := by
  obtain ⟨q, c, g, mem, inv⟩ := Bound.Base.exists_const (E := .range (H.banded z).pt) (Exact.rich k) le_top (Residues.swaps k) (x := x) trivial
  replace c : q ∈ (H.banded z).ring := Bound.Base.const_mem le_top c
  refine ⟨⟨g, mem⟩, ⟨_, sub_mem (mul_mem c mem) (one_mem _)⟩, show x * g = q * g - 1 by rw [← inv]; noncomm_ring, fun m => ?_⟩
  let b : z.OddSiteBox R.curve m := Classical.ofNonempty
  have has (x) := has_value (b.integral _ (H.doubled.integral le_rfl b x))
  have u : Bound.Base.Has _ g _ := has ⟨g, mem⟩; have v : Bound.Base.Has _ (q * g - 1) _ := ((has ⟨q, c⟩).mul u).sub Bound.Base.has_one
  change 1 ≤ ‖b.g • value (b.val H.doubled) g‖ + _ + _ ∧ _ ≤ ‖b.g • value (b.val H.doubled) (q * g - 1)‖ + _ + _
  rw [rank_smul, rank_smul, v.value_eq]
  have a := H.rk_map_le b .fst t e h; have d := H.rk_map_le b .snd t e h
  have le := value_graph_le (has ⟨q, c⟩) u (mul_eq_one_comm.1 inv)
  rw [b.width, Nat.card_unique, Nat.cast_one, one_mul, Nat.cast_succ] at a d
  rw [top_unique (a := x.graph.map .fst) fun v _ => Lin.Sub.mem_map.2 ⟨Sum.elim v fun _ => x (v ()), mem_graph_iff.2 rfl, by simp⟩, rk_top, Nat.card_unique, Nat.cast_one] at a
  exact ⟨a.trans (add_le_add (add_le_add (rk_mono le.1) le_rfl) le_rfl), d.trans (add_le_add (add_le_add (rk_mono le.2) le_rfl) le_rfl)⟩

theorem deep {I : Type} [Countable I] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (a : I → (H.banded z).ring) (h : H.isGeneric.whole 𝒰 (ultraproductOpHom 𝒰 (a · |>.1)).graph)
    {r : ℕ → ℝ} (lim : ∀ m, Tendsto (fun i => ‖((H.banded z).box m).ρ (a i)‖) 𝒰 (𝓝 (r m))) : Tendsto r atTop (𝓝 ‖ultraproductOpHom 𝒰 (a · |>.1)‖) := by
  have t := tendsto_ultraproductOpHom 𝒰 (a · |>.1)
  refine Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨T, p, small⟩ := (bounded_ultralimit_iff_eventually_small 𝒰 _ fun _ => one_pos).1 (graph_ultraproductOpHom 𝒰 (a · |>.1) ▸ h) (ε / 7) (by linarith)
  filter_upwards [(tendsto_const_nhds (x := 2 * T).div_atTop (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := 1)))).eventually_lt_const
    (show 0 < ε / 7 by linarith)] with m l
  have x := le_of_tendsto_of_tendsto' (lim m) t fun _ => ((H.banded z).box m).norm_le _
  have y := le_of_tendsto_of_tendsto t (((lim m).add_const _).add_const _) (small.mono fun i s => H.norm_le z p (by linarith) (a i) (mul_one T ▸ s) m)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end ContainsCurveConstants
end FormsAsCovers.Summit.Prime
