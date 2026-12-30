import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ParameterFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.BaseHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open FormsAsCovers.Summit.Products.Lat (unit_mem)

local notation "I" => ℕ × ℕ × ℕ

section
variable {F P : Type} [OpField F] [Divisors P] {d n : ℕ} {X : Model P d} {Y : X.Over} {U : P → ℝ} {η : ℝ}

theorem exists_narrow (big : X.IsBig U) {τ} (m : τ ∈ Y.wideSec 0) (p : 0 < η) : ∃ σ β : I → Y.Ring, (∀ q, β q ∈ Y.all.sec (η • U) ∧ σ q ∈ Y.all.sec (η • U)) ∧
    (IsUnit (Y.seq σ) ∧ Y.seq σ ∈ Y.wideSec 0) ∧ Y.seq σ * τ = Y.seq β := by
  have c := Divisors.unit_mem (zero_mem (Grand.Limit.units P))
  obtain ⟨y, rfl, t⟩ := (mem_wideSec c).1 m
  obtain ⟨s, sec, lim⟩ := exists_slow' (fun _ (s : ℝ × Y.Ring × Y.Ring) => s.1 ≤ η ∧ s.2.2 ∈ Y.all.sec (s.1 • U) ∧ s.2.1 ∈ Y.all.sec (s.1 • U))
    (fun q s => max s.1 (max (1 - ‖Y.fn s.2.1‖) ‖Y.fn s.2.1 * y q - Y.fn s.2.2‖)) (fun _ => ⟨0, p.le, zero_mem _, zero_mem _⟩) fun ε z => by
      obtain ⟨θ, pos, lt⟩ := exists_pos_mul_lt (lt_min p z) 2
      have u := Divisors.smul_mem pos.le big.1
      refine (t.eventually (Y.nearby_cleared c u (big.smul pos).pos z)).mono fun q h => ?_
      obtain ⟨_, ⟨τ, m, rfl⟩, -, w, large, small, k⟩ := h.fresh (Set.countable_singleton _) Set.countable_empty
      obtain ⟨_, ⟨β, n, rfl⟩, _, ⟨z, rfl⟩, e⟩ := Submodule.mem_sup.1 (k _ rfl)
      have le : θ • U ≤ (2 * θ) • U := smul_le_smul_of_nonneg_right (by linarith) big.nonneg
      exact ⟨(2 * θ, τ, β), ⟨lt.le.trans inf_le_left, Y.sec_le (by simpa using le) n, Y.sec_le le m⟩, max_le (lt.le.trans inf_le_right) <|
        max_le (sub_le_comm.1 large) ((congrArg norm (sub_eq_of_eq_add' e.symm)).trans_le ((Laurent.rank_mul_le_left ..).trans small))⟩
  have mono {q ε t} (l : (s q).1 ≤ ε) (m : t ∈ Y.all.sec ((s q).1 • U)) := Y.sec_le (smul_le_smul_of_nonneg_right l big.nonneg) m
  simp only [max_le_iff] at lim
  refine ⟨(s · |>.2.1), (s · |>.2.2), fun q => (sec q).2.imp (mono (sec q).1) (mono (sec q).1), ⟨isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (le_of_forall_sub_le fun ε z =>
    ge_of_tendsto (tendsto_mk₃ _) ((lim ε z).mono fun _ l => sub_le_comm.1 l.2.1))), (mem_wideSec c).2 ⟨_, (seq_apply _).symm, fun N v => ?_⟩⟩, ?_⟩
  · obtain ⟨ε, v, z⟩ := ((eventually_mem_nearby c big.1 v).and self_mem_nhdsWithin).exists
    exact nearby_sec ((lim ε z).mono fun q l => Y.sec_le (zero_add _).ge (mono l.1 (sec q).2.2)) v
  rw [seq_apply, seq_apply, ← RingHom.map_mul, ← sub_eq_zero, ← RingHom.map_sub]
  exact null_iff.2 fun ε z => (lim ε z).mono fun _ l => l.2.2

theorem divides_pencil (Y : X.Over) (φ : X.E n) (e : ∀ p, U p = max 0 (X.val n p φ)) : Products.Lat.Divides Y ![1, Products.Lat.unit Y φ] U ((d + 1 : ℝ) ^ 2 • U) := by
  convert! Products.Lat.divides_units Y (φ := ![0, φ]) (v := U) (fun p => ?_) using 1
  · ext1 j; fin_cases j <;> simp
  rw [e]; exact ⟨(max_choice 0 (X.val n p φ)).elim (fun e => ⟨0, by simp [e]⟩) (⟨1, ·.symm⟩), Set.forall_mem_range.2 (by simp)⟩

variable {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S} {L : Flat fun _ => M} {φ : X.E n} {u : ℝ × ℝ}

omit [Consts Y.C F] in
theorem narrow_inv {y : Y.flat.Fnˣ} (m : y.1 ∈ Y.wideSec (X.val n · φ)) : y⁻¹.1 * Y.steady (Products.Lat.unit Y φ) ∈ Y.wideSec 0 :=
  wideSec_mono (fun _ => by simp) (Y.wide.mul (inv_mem_wideSec m) (steady_mem (unit_mem Y fun _ => le_rfl)))

theorem NearSectionPair.Trivial.exists_scalar (R : T.Trivial L) (even : T.IsEven L) (p : 0 ≤ u) {x : Subring.center Y.Ring} (m : x.1 ∈ Y.all.sec (T.deg u)) :
    ∃ z, R.Jets u (Free.act L · · (Y.steady x)) z ∧ (R.plane even).Commutes .univ u z := by
  have comm {a b a' b' : Deg H} {y} (k : y ∈ Y.wideSec ↑(b - a)) (e : a + T.deg u = a') (f : b + T.deg u = b') (v) :
      Free.act L a' b' y (Free.act L a a' (Y.steady x) v) = Free.act L b b' (Y.steady x) (Free.act L a b y v) := by
    subst e f; rw [Free.act_act L (steady_mem (by simpa using m)) (by rwa [add_sub_add_right_eq_sub]), Free.act_act L k (steady_mem (by simpa using m)), (NearSectionPair.commute_steady x y).eq]
  obtain ⟨z, j⟩ := R.jets_seq (s := fun _ : I => x.1) p (fun _ => m) (Lies.of_fixed fun g => funext fun _ => smul_center g x)
  exact ⟨z, j, j.commutes even (j.lies T.off_free le_rfl fun c _ _ _ e => comm (by simpa using T.emb_mem c) e e) fun v w _ _ k => comm (map_sub T.deg w v ▸ k) (map_add ..).symm (map_add ..).symm⟩

end

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex}
  {𝓣 : F.Two} {S : Set (Op F.lin)} {W : Counted P} (H : Marked F W) (B : Diagonal.Base 𝓣 S) (A : W.Atlas) {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull}

def HasHalves : Prop := ∀ j (t : ℚ), ∃ u, HasMatrices H B A (t • H.half j) u

variable {H B A}

set_option maxHeartbeats 800000 in
theorem eventually_hasHalves {H₀ : W.Holds 𝓣} {ρ} (h : H.Scales H₀ ρ) : ∀ᶠ B in large 𝓣, ∀ᶠ A in W.models, HasHalves H B.2 A := by
  have (j) (t : ℚ) : ∃ u, ∀ᶠ B in large 𝓣, ∀ᶠ A in W.models, HasMatrices H B.2 A (t • H.half j) u := by
    obtain ⟨a, k⟩ : ∃ a, 𝓣.isUnits_sq.Agrees (-((t * ρ j) • Pi.single j 1)) a := by have := 𝓣.isUnits_sq.agrees_rep (-((t * ρ j) • Pi.single j 1)); exact ⟨_, this⟩
    refine ⟨fun i => ofFEmb (F.flows (-.log (ρ 0)) (-.log (ρ 1))) (Grand.Volume.ofMap (a i).1), eventually_hasMatrices H (fun i => (((Group.isUnit (a i)).map (Units.coeHom _)).map Grand.Volume.ofMap).map _) ?_⟩
    convert H₀.mono k using 2
    · rw [h.half, smul_smul, map_neg, map_rat_smul, Source.Holds.half, smul_neg]
    exact (Variety.emb (Op W.Ω) W.F).injective ((h.hom _).trans (congrArg H₀.hom (Op.graph_inj.1 (by simp only [graph_ofFEmb, F.flows_flows, add_neg_cancel, F.flows_zero]))))
  choose u k using this
  exact (eventually_all.2 fun j => eventually_countable_forall.2 (k j)).mono fun _ k => (eventually_all.2 fun j => eventually_countable_forall.2 (k j)).mono fun _ k j t => ⟨_, k j t⟩

namespace IsBase
variable (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K) {K₀ : (convex P).Convex} (low : ∀ v, poles H v ∈ Deg K₀)

omit [IsCover F] in
theorem plane_hasPencils (halves : HasHalves H B A) {M : (f.under Y).Mod K₀} {flat : Flat fun _ => M} (R : (h.baseComparison U Λ low).Trivial flat) (even : (h.baseComparison U Λ low).IsEven flat) :
    Plane.HasPencils (T := h.baseComparison₂ U Λ dom) (R.plane even) := fun t p => nonempty_prod.2 <| Fin.forall_fin_two.1 fun j => show Nonempty (Plane.Pencil (T := h.baseComparison₂ U Λ dom) _ (axis j t)) by
  obtain ⟨⟨n, m⟩, u, k⟩ := And.intro h.units (halves j t)
  obtain ⟨i, -, mono⟩ := lowMatrices h U Λ low R even k (Submodule.smul_mem _ t (m j)) (.of_forall fun _ => trivial)
  have t0 := (Rat.cast_pos (K := ℝ)).2 p
  obtain ⟨φ, x, mono, e⟩ : ∃ (φ : A.model.E n) (x : _), (h.baseComparison U Λ low).IsMonomial φ x ∧ ∀ p, poles H (axis j t) p = max 0 (A.model.val n p φ) := ⟨_, _, mono, fun p =>
    .trans (by fin_cases j <;> simp [poles, axis, mul_max_of_nonneg _ _ t0.le, max_comm]) (congrArg _ (Val.map_rat (W.val p) t (H.half j)).symm)⟩
  obtain ⟨z, jets, commutes⟩ := R.exists_scalar even (u := axis j t) (by fin_cases j <;> simp [axis, Prod.le_def, p.le]) (unit_mem (f.under Y) fun p => le_sup_right.trans (e p).ge)
  obtain ⟨y, eq, mem, -⟩ := mono.jets even h.big (fun p => le_sup_right.trans (e p).ge) jets
  have up {y} (m : y ∈ (f.under Y).wideSec 0) : y ∈ Y.wideSec 0 := (mem_wideSec (Divisors.unit_mem (zero_mem _))).2 <| ((mem_wideSec (Divisors.unit_mem (zero_mem _))).1 m).imp fun _ =>
    .imp_right (·.mono_right ((nearby_under f Y (Divisors.unit_mem (zero_mem _))).trans (nearby_mono f.isPull.linear.map_zero.le)))
  have same : (Products.Lat.unit (f.under Y) φ).1 = (Products.Lat.unit Y (f.exp n φ)).1 := by simp only [Products.Lat.unit, ← f.x]; rfl
  refine ⟨_, divides_pencil Y (f.exp n φ) fun x => ?_, z, ⟨commutes.1, commutes.2, commutes.3, commutes.4⟩,
    ⟨_, up (narrow_inv mem), Eq.trans (eq ▸ y.mul_inv_cancel_left _ : Yoneda.up (h.baseComparison U Λ low).ι z * _ = _) (congrArg Y.steady same)⟩, fun η pos => ?_, y, eq⟩
  · refine .trans (?_ : pull _ x = _) (congrArg _ (congrFun (f.val n φ) x).symm)
    obtain ⟨q, k⟩ | k := f.isPull.apply x <;> simp only [k, e, max_self]
  obtain ⟨σ, β, sec, ⟨unit, narrow⟩, e⟩ := exists_narrow (Y := f.under Y) ⟨(h.baseComparison U Λ low).isConvex zero_le_one, (h.baseComparison U Λ low).nonneg zero_le_one, h.big⟩
    (narrow_inv (Y := f.under Y) (φ := φ) (y := (mono.isUnit.map (Yoneda.up U.ι)).unit) mono.mem) pos
  have le : η • poles H 1 ≤ poles H (η, η) := fun _ => by simp [poles, mul_add]
  refine ⟨β, σ, x, fun q => (sec q).imp (f.sec Y <| (f.under Y).sec_le le ·) (f.sec Y <| (f.under Y).sec_le le ·), ⟨unit, up narrow⟩, mono.mirrored, (congrArg (· * _) e.symm).trans ?_⟩
  rw [← same, ← (NearSectionPair.commute_steady ..).eq, mul_assoc, mul_assoc]
  exact congrArg (_ * ·) ((congrArg (_ * ·) (IsUnit.val_inv_mul _)).trans (mul_one _))

omit [IsCover F] in
theorem exists_plane {Y : X.Over} (U : ConstantCompositum (toFn H f Y.flat)) (Λ : (thin U.change B).Layout) (two : d + 1 = 2) (big : A.model.IsBig K₀) (low : ∀ v, poles H v ∈ Deg K₀)
    (halves : HasHalves H B A) (𝒪 : Order Y.flat.C U.F) :
    ∃ Γ : Plane Λ.exchange U.ι (h.baseComparison₂ U Λ dom).reserved, Γ.HasPencils ∧ ∀ v, (f.under Y.flat).wideSec (poles H v) ≤ Γ.wide v := by
  obtain ⟨E, g, a, tidy⟩ := exists_tidy (Free.sheaf (f.under Y) (inv_pos.2 h.big) K₀)
  obtain ⟨_, γ, b, -⟩ := exists_tidy (Free.sheaf (f.under Y) one_pos K₀)
  obtain ⟨flat⟩ : Nonempty (Flat fun _ => E.M) := nonempty_flat big (fun a => (ENNReal.exists_nat_gt (E.plain.isOver a).finite).imp fun _ l _ => l.le) tidy.thick
  obtain ⟨line, even⟩ := (h.lowPencils U Λ low).isLine (E := E) flat big h.big tidy ((hasSectionRanks_sheaf _ _ K₀).of_iso g a.iso) fun p => by
    rw [(h.lowPencils U Λ low).vol_eq two ((hasSectionRanks_sheaf _ one_pos K₀).of_iso γ b.iso) p, mul_comm]; exact mul_inv_cancel_right₀ h.big.ne' _
  obtain ⟨R⟩ := line.nonempty_trivial 𝒪
  exact ⟨R.plane even, h.plane_hasPencils U Λ dom low halves R even, fun _ => le_rfl⟩

end FormsAsCovers.Summit.Prime.Yoneda.IsBase
