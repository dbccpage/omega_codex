import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.LayerCosets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Graded.MovingRows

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

variable {H ℒ 𝔎 Λ W ι ι' κ α : Type} [Group H] [Group 𝔎] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ} [Ring Λ] [AddCommGroup W] [Module Λ W] {G : Gauge Λ} [Fintype ι]
  [Fintype ι'] [Fintype κ] [Fintype α] {𝓣 𝓓 : Finset ℚ} {ζ ε : ℝ≥0∞} {D e : ι → ℚ} {t : ℚ}

theorem trade_eq {R R₂ : Type} [OpField R] [OpField R₂] (y x : R →ₒ R₂) {ϑ Θ : R} (a : IsScalar ϑ) (b : IsScalar Θ) (J θ N N' σ σ') :
    moveHom J (y (θ * ϑ * N') * x σ - x Θ * od (x N * y σ')) = moveHom J (y (od ϑ)) * moveHom J (y (θ * N') * x σ) - moveHom J (x (od (Θ * N))) * moveHom J (y (od σ')) := by
  simp only [← (a.commute θ).eq, map_mul, map_sub, a.odd_eq_self, b.odd_eq_self, Variety.map_oddEmbedding, mul_assoc]

variable (Q mem) in
def Move.eqs (X : Move α M 𝓣 ζ D e) (Y : Denom α 𝕐 𝓣 ζ D e) (q : ι → κ → M.X.Lim) : Set ((ℚ × ℚ) × (𝕊).R) :=
  .range fun z : ι × α × κ => ((D z.1 + e z.1, D z.1 + e z.1), moveHom relationSites (X.eqn Q mem Y q z))

namespace LayerParameters
variable (P : LayerParameters Q mem H 𝓒)

structure IsNear (β : Set (GL (Fin n) 𝔸)) : Prop where
  le : 𝔾 ≤ Label n
  settles : NearlyContainsFixedTheta γ
  shrink : Tendsto (fun l => 𝓒.label '' 𝓒.cell l) atTop (𝓝 1).smallSets
  dense (c : H) : ∀ x ∈ 𝓒.E, (𝓒.label (P.act.incl c) * x).1 ∈ closure 𝔾
  isOpen : IsOpen β
  sub : Subtype.val '' 𝓒.set ⊥ ⊆ β

variable {P} in
abbrev Place.Thin (p : P.Place) (X : P.Layers) (B : X.J → Set ((ℚ × ℚ) × (𝕊).R)) (l : t ≤ P.top) (ε : ℝ≥0∞) : Prop :=
  (P.aim true l (4 * P.b) {5 * P.b}).CopiesNearlyGenerated (fun ω => (p.top X ω).mul (gens (B ω.2))) (p.bot X) (p.top X) (𝓒.index p.l) (Fintype.card p.I * P.R P.r₁) (Fintype.card p.I * ε)

variable (ι κ) in
theorem exists_layers {β} (h : P.IsNear β) (inside : ∀ t ∈ 𝓓, t ∈ P.𝓔 ∧ t ≤ P.top) (lt : ∀ t ∈ 𝓣, P.b < t) {ζ : ℝ≥0} (pζ : 0 < ζ) : ∃ (α : Type) (_ : Fintype α), ∃ δ > 0,
    ∀ {D : ι → ℚ} {q : ι → κ → M.X.Lim}, (∀ r, D r ∈ Set.Icc 0 P.b) → (∀ r i, q r i ∈ Blur.sec M.X.Lim (D r)) → AreFixed Q γ δ D q →
    ∃ (e : ι → ℚ) (Y : Denom α 𝕐 𝓣 ζ D e) (X : P.Layers), (∀ r, IsSlim 𝕐 P.b P.top ζ (e r)) ∧ ∀ᶠ p in P.places, ∃ Z : X.J → Move α M 𝓣 ζ D e, (∀ j, (Z j).g.1 ∈ β) ∧
      ∀ t m, p.Thin X (fun j => (Z j).eqs Q mem Y q) (inside t m).2 (6 * .ofReal (P.ν / M.X.tower.v) * ζ + ζ) := by
  obtain ⟨pb, -, u, pu, room, layers⟩ := P.counts
  have pb' : (0 : ℝ) < P.b := by positivity
  have pζ' := ENNReal.coe_pos.2 pζ
  obtain ⟨α, _, moves⟩ := exists_denom ι κ Q mem h.le h.settles pb lt pζ' P.top (((𝓒.compact ⊥).mul (𝓒.isCompact.inter_right isClosed_univ)).inter_right
    ((isClosed_closure (s := (𝔾 : Set (GL (Fin n) 𝔸)))).preimage continuous_subtype_val)) h.isOpen fun x m => ⟨h.sub ⟨x, m.1, rfl⟩, m.2⟩
  obtain ⟨N, many⟩ := ENNReal.exists_nat_mul_gt pζ'.ne' (ENNReal.ofReal_ne_top (r := P.r₃ * P.u ^ (𝕊).d))
  obtain ⟨ε, pε, layers⟩ := layers (2 ^ N * Fintype.card (ι × α × κ))
  obtain ⟨δ, pδ, moves⟩ := moves ε pε
  refine ⟨α, ‹_›, δ, pδ, fun {D q} mD mq fixed => ?_⟩
  obtain ⟨e, Y, slim, η, pη, O, nhds, moves⟩ := moves mD fixed
  obtain ⟨J, _, _, 𝔪, y, made, chain, few⟩ := layers (fun x => (x.1⁻¹ * ·) ⁻¹' O) (fun x => (continuous_const_mul _).tendsto' _ _ (inv_mul_cancel _) nhds) η pη
  choose _ often fair using fun t : 𝓓 => exists_often_of_sum_excess_mul_le (α := ι × α × κ) P.act P.same P.hom P.pure P.small chain made (P.aim true (inside t t.2).2 (4 * P.b) {5 * P.b}) (w₀ := 3 * P.b)
    (by positivity) (show _ < 4 * P.b by linarith) (lt_add_of_pos_right _ pu) (by simp only [Finset.mem_singleton, forall_eq]; push_cast; constructor <;> linarith) P.pos₁ pζ'
    (E := (3 * P.b, 2 * P.b)) (show (P.b + 2 * P.b : ℝ) ≤ _ by push_cast; linarith) (N := N) pζ (fun l => by
      rw [Finset.image_singleton, Finset.sum_singleton]; exact (P.total l (inside t t.2).2 le_rfl).trans (many.le.trans (mul_le_mul_left le_self_add _)))
    fun l F (f : MultipliersCardLe (fun j => 𝓒.near' 𝕊 (((y j).1⁻¹ * ·) ⁻¹' O) η ε _) _ l F) => by simpa [DirectImageDegrees.D, deg_apply] using few t (inside t t.2).1 l F f
  refine ⟨e, Y, ⟨J, 𝔪, chain, made⟩, slim, eventually_places.2 ((eventually_all.2 (often · |>.eventually)).mono fun g good => ?_)⟩
  filter_upwards [eventually_all.2 fun t => fair t g.I g.g (good t), tendsto_smallSets_iff.1 h.shrink O nhds] with l fair tight c
  choose U moves covers using fun i => moves (𝓒.label (P.act.incl c) * y i) ⟨𝓒.mem_box.2 ⟨_, c.2, _, ⟨(y i).2, trivial⟩, rfl⟩, h.dense c _ (y i).2⟩
  choose Z mZ near using moves
  refine ⟨Z, mZ, fun t mt => ?_⟩
  replace fair := fair ⟨t, mt⟩ c (fun z => deg (D z.1 + e z.1, D z.1 + e z.1)) (fun j z => od ((Z j).eqn Q mem Y q z)) fun i z => by
    have p := Rat.cast_nonneg (K := ℝ) |>.2 (add_nonneg (mD z.1).1 (slim z.1).low.1)
    refine ⟨⟨⟨p, p⟩, show ((D z.1 + e z.1 : ℚ) : ℝ) ≤ 3 * P.b ∧ ((D z.1 + e z.1 : ℚ) : ℝ) ≤ 2 * P.b by norm_cast; constructor <;> linarith [(mD z.1).2, (slim z.1).low.2]⟩,
      move_mem' (S := 𝕊) (D := deg _) odd ((Z i).eqn_mem Q mem Y mq z), ((near i z).subset fun _ m => ?_).move odd⟩
    obtain ⟨a, ma, v, mv, rfl⟩ := 𝓒.mem_box.1 m
    convert covers i _ (tight ⟨_, ma, rfl⟩) _ mv.2 using 1
    rw [mul_assoc, (𝓒.comm _ (y i).2).left_comm]; simp [mul_assoc]
  have relationSites (f : (𝕊).R) : moveHom relationSites f = od (od (od (od f))) := by simp only [od, moveHom_apply, Variety.move_move']; rfl
  simpa only [Place.Thin, Move.eqs, gens, ← Set.range_comp, Function.comp_def, Prod.map, id, relationSites] using fair

namespace Layers
variable {P} (X : P.Layers) (const : consts M.X.Lim →+* Module.End Λ W) {m : ℝ≥0} (size : .ofReal (P.ν / M.X.tower.v) * G (⊤ : Submodule Λ W) ⊥ ≤ m)
  (Y : Denom α M.X.geometry.toSpace 𝓣 ζ D e) {q : ι → κ → M.X.Lim} (mq : ∀ r i, q r i ∈ Blur.sec M.X.Lim (D r)) (pD : ∀ r, 0 ≤ D r ∧ 0 ≤ e r) (l : t ≤ P.top) (pζ : 0 < ζ)
include size mq pD pζ

theorem rows (m₃ : 3 * P.b ∈ 𝓣) (f : ι' → ι) {U : ι' → Submodule Λ (κ → W)} (shut : ∀ r, IsConstantStable const (U r)) (lU : ∀ r, .ofReal (P.ν / M.X.tower.v) * G (U r) ⊥ ≤ m) :
    ∀ᶠ p in P.places, ∀ (Z : X.J → Move α M 𝓣 ζ D e) {ε}, p.Thin X (fun j => (Z j).eqs Q mem Y q) l ε → ∀ᶠ s in P.stages, ∀ Z₁, (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z₁ →
      rel const (s.π true) (D <| f ·) (q <| f ·) U ≤ Z₁ →
      p.Mean X (fun ω => G (s.times const true (p.top X ω) (s.rowsOn const false true (fun r => D (f r) + e (f r)) (fun r => (Z ω.2).row q (f r)) U) (t, 5 * P.b))
        (s.times const true (p.bot X ω) ⊤ (t, 5 * P.b) ⊔ Z₁ (5 * P.b)))
        (Fintype.card ι' * (m * ζ + P.R P.r₃ * (m * ζ)) + (m * ε + P.R P.r₁ * (tensorSubquotient const (s.π true) ⊤ Z₁).len G P.b)) := by
  have low (r) : t - (D (f r) + e (f r)) ≤ P.top := by linarith [pD (f r)]
  filter_upwards [eventually_all.2 fun r => X.eventually_layer_bound (low r) pζ] with p fair Z ε thin
  filter_upwards [eventually_rows (ν := fun _ => P.ν) (τ := fun _ => P.τ) (G := G) const (t := t) (T := 5 * P.b) (w₃ := 2 * P.b) (D := fun r => D (f r) + e (f r))
    (q := fun ω r => (Z ω.2).row q (f r)) (B := fun ω => (Z ω.2).eqs Q mem Y q) (Ω := p.I × X.J) (a := P.aim true l (4 * P.b) {5 * P.b}) (𝔪 := p.top X)
    (a₃ := fun r => P.aim true (low r) (2 * P.b) {5 * P.b}) thin fair ⟨rfl, rfl, rfl, rfl, Finset.mem_singleton_self _⟩
    (fun _ => ⟨rfl, rfl, rfl, rfl, Finset.mem_singleton_self _, rfl⟩) (p.spans_bot X) (p.off X)
    (fun _ => ⟨Set.range_subset_iff.2 fun z => graded_move relationSites (Move.eqn_mem Q mem _ Y mq z), Set.countable_range _⟩) shut size lU (fun _ _ => Move.row_mem _ mq _)
    (fun r => (Y.fills (f r)).mem) (fun r i => snd_mem (mq (f r) i)) (fun r => by rw [show 5 * P.b - 2 * P.b = 3 * P.b by ring]; exact (Y.fills _).onto _ m₃)
    fun ω r a => ⟨(𝕊).snd (Y.N (f r)) * (𝕊).fst ((Z ω.2).σ (f r) a), by simpa using (𝕊).graded.mul_mem (snd_mem (Y.mem (f r))) (fst_mem (((Z ω.2).fills (f r)).mem a)), 
      fun i => ⟨(f r, a, i), by unfold Move.eqn; rfl⟩⟩,
    eventually_all.2 fun r => eventually_all.2 fun i => Stage.eventually_has (mq (f r) i)] with s rows has Z₁ st le
  replace rows := rows Z₁ (Z₁ ·.2) (s.laws const st) (st.pull (s.isMaps true)) le_rfl fun r E =>
    le_trans (b := s.rowsOn const true true (D <| f ·) (q <| f ·) U E) (le_iSup_of_le r le_rfl) <| by
      rw [s.rowsOn_eq const true has]; dsimp only
      rw [s.flat_off true (s.𝓢.one_mem' E) (.of_fixed smul_one)]
      exact Submodule.map_le_iff_le_comap.2 fun ξ x => st (s.maps true (s.𝓢.one_mem' E)) ξ (le _ x)
  rw [show 5 * P.b - (P.aim true l (4 * P.b) {5 * P.b}).w = P.b by dsimp only; ring] at rows
  exact rows.trans_eq (by ring)

theorem edge [IsDirectedOrder ℒ] (mt : t ∈ P.𝓔) (m₂ : t - 2 * P.b ∈ 𝓣) (r i) (c : IsScalar (q r i)) :
    ∀ᶠ p in P.places, ∀ (Z : X.J → Move α M 𝓣 ζ D e) {ε}, p.Thin X (fun j => (Z j).eqs Q mem Y q) l ε → ∀ᶠ s in P.stages, ∀ Z₁, (tensorSubquotient const (s.π true) ⊤ ⊥).Stable s.𝓡 Z₁ →
      p.Mean X (fun ω => cokernelLength₂ G const (s.flat true) (s.cut (p.top X ω)) (s.times const true (p.bot X ω) ⊤ ⊔ (Z₁ ·.2))
        (prods const (s.flat true) {unsharedSection Q mem false (D r, shift M (Z ω.2).g (q r i))} (prods const (s.flat true) {unsharedSection Q mem true (D r + e r, q r i * Y.N r)} ⊤)) (t, 5 * P.b))
        (2 * (m * ζ + P.R P.r₃ * (tensorSubquotient const (s.π true) ⊤ (Z₁ ⊔ spread const (s.π true) {(D r + e r, q r i * Y.N r)})).len G (3 * P.b)) + (m * ζ + P.R P.r₂ * (m * ζ)) +
          (m * ε + P.R P.r₁ * (tensorSubquotient const (s.π true) ⊤ Z₁).len G P.b)) := by
  filter_upwards [X.eventually_kleiman_bound const size l pζ, X.eventually_kleiman_bound const size (t := t - D r) (by linarith [pD r]) pζ,
    X.fills const size (T := 5 * P.b - (D r + e r)) (by linarith [pD r]) mt pζ] with p one two fills Z ε thin
  filter_upwards [one, two, fills, DirectImageDegrees.CopiesNearlyGenerated.eventually_near (ν := fun _ => P.ν) (τ := fun _ => P.τ) (B := fun ω => (Z ω.2).eqs Q mem Y q) (Ω := p.I × X.J)
      (a := P.aim true l (4 * P.b) {5 * P.b}) (𝔪 := p.top X) const thin
      ⟨rfl, rfl, rfl, Finset.mem_singleton_self _⟩ (p.spans_bot X) (p.off X) (fun _ => Set.forall_mem_range.2 fun _ => ⟨_, rfl⟩) size,
    Stage.eventually_has ((sections M.X.Lim).mul_mem (mq r i) (Y.mem r)), eventually_all.2 fun j => Stage.eventually_has (shift_mem (Z j).g (mq r i)),
    eventually_all.2 fun j => eventually_all.2 fun a => Stage.eventually_has (((Z j).fills r).mem a),
    eventually_all.2 fun j => eventually_all.2 fun z => stages_mem (graded_move relationSites ((Z j).eqn_mem Q mem Y mq z)),
    eventually_all.2 fun j => eventually_all.2 fun a => stages_mem (graded_move relationSites ((𝕊).graded.mul_mem
      (fst_mem (s := od (Z j).θ.1.1 * od ((Z j).N r)) (const_mul_mem (moveConsts odd (Z j).θ.1).2 (Image.move_mem odd ((Z j).mem r))))
      (snd_mem (s := od (Y.σ r a)) (Image.move_mem odd ((Y.fills r).mem a)))))] with s one two fills near mx mϑ my mB mg Z₁ st
  replace mB (j) : (Z j).eqs Q mem Y q ⊆ s.𝓢.all := Set.range_subset_iff.2 (mB j)
  replace near := near (mB ·.2) Z₁ st
  rw [show 5 * P.b - (P.aim true l (4 * P.b) {5 * P.b}).w = P.b by dsimp only; ring, mul_left_comm, mul_assoc, ← mul_add] at near
  refine ((((one Z₁ st (_, _) mx).add (fills (fun j => .range fun a => (D r + e r, (Z j).σ r a)) (fun j => Set.forall_mem_range.2 (my j))
    fun j => ((Z j).fills r).onto _ m₂)).add near).add (two Z₁ st (_, _) mx)).mono (fun ω => ?_) (le_of_eq (by ring))
  have rep := s.isRep true
  refine (cokernel_mul_le G rep (Z' := s.times const true (p.bot X ω) ⊤ ⊔ (Z₁ ·.2)) (s.cut_subset _) ((mϑ ω.2).unsharedSection false) (fun _ m => s.relationSites_comm m _) (prods_sup.trans_le
    (sup_le_sup (s.relationSites_le const true _ ((mϑ ω.2).unsharedSection false) _) (s.scalar_le const st ((mϑ ω.2).unsharedSection false) ?_ _)))).trans
      (add_le_add ?_ (le_of_eq (congrArg _ (Prod.ext rfl (sub_zero _)))))
  · rw [unsharedSection_scalar _ _ (c.map _)]; exact scalar_side _ (c.map _)
  refine (cokernelLength_le_add_of_le_sup G (prods_trade rep (B := unsharedSection Q mem false '' .range fun a => (D r + e r, (Z ω.2).σ r a)) (Set.singleton_subset_iff.2 (mx.unsharedSection true))
    (Set.image_subset_iff.2 (Set.range_subset_iff.2 (my ω.2 · |>.unsharedSection false))) (mB ω.2) ((mϑ ω.2).unsharedSection false) ?_)).trans
      (add_le_add ((cokernel_mul_le G rep (s.cut_subset _) (mx.unsharedSection true) (fun _ m => s.relationSites_comm m _) (le_sup_of_le_left (s.relationSites_le const true _ (mx.unsharedSection true) _))).trans
        (add_le_add le_rfl (le_of_eq (congrArg _ (Prod.ext (sub_zero _) rfl))))) (G.anti_right (sup_le_sup_left (s.times_le const st _ _) _)))
  rintro _ rfl _ ⟨_, ⟨a, rfl⟩, rfl⟩
  refine ⟨_, ?_, (r, a, i), Prod.ext (Prod.ext (zero_add _).symm (add_zero _).symm) (trade_eq (R := M.X.Lim) (𝕊).fst (𝕊).snd (c.map (shift M (Z ω.2).g)) c ..)⟩
  simpa [unsharedSection] using! mg ω.2 a

end Layers
end LayerParameters
end FormsAsCovers.Blur.ModuleRanks.Layer
