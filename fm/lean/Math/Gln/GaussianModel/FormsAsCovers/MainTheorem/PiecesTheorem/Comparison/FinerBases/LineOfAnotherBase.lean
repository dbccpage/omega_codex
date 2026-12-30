import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.Reduction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.Pencils

set_option synthInstance.maxSize 1024
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume
open Fintype (card)
open FormsAsCovers.Summit.Products.Lat (unit_mem)
open FormsAsCovers.Summit.Products (xs)

local notation "I" => ℕ × ℕ × ℕ
variable {P' P₁ : Type} [Divisors P'] [Divisors P₁] {d' d₁ : ℕ} {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex} {X₁ : Model P₁ d₁} {K₁ : (convex P₁).Convex} {side : Beside Y.K X₁}
  {V : side.toOver.Mod K₁} {flat : Flat fun _ => V}

theorem nearby_countable (Y : X.Over) (D) : (Y.nearby D).IsCountablyGenerated := ((Y.hasBasis_nearby D).to_hasBasis (p' := fun _ : ℕ => True) (s' := fun n => {a | Y.IsNearly (1 / (n + 1)) D a})
    (fun _ p => (exists_nat_one_div_lt p).imp fun _ l => ⟨trivial, fun _ => .mono l.le le_rfl⟩) fun _ _ => ⟨_, Nat.one_div_pos_of_nat, le_rfl⟩).isCountablyGenerated

namespace NearSectionPair.Trivial
variable {F E : Type} [OpField F] [OpField E] [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair K S} {T' : NearSectionPair (Y := side.toOver) K₁ S} (R : T'.Trivial flat) (even : T'.IsEven flat)
  (sites : T'.reserved = T.reserved) (j : F →ₒ E) (ψ : E →ₒ side.toOver.Fn) (e : ∀ x, ψ (j x) = T'.ι x) {θ : ℝ × ℝ} {y : Subring.center side.toOver.Ring}

abbrev wider : Plane S T'.ι T.reserved := { R.plane even with E, field := inferInstance, j, ψ, comp := e, dense := sites ▸ (R.plane even).dense }

theorem exists_wider (p : 0 ≤ θ) (unit : IsUnit y) (m : y.1 ∈ side.toOver.all.sec (T'.deg θ)) : ∃ z, R.Jets θ (Free.act flat · · (side.toOver.steady y)) z ∧
    (R.wider even sites j ψ e).Scalar θ (side.toOver.steady y) z ∧ ∀ U, (R.wider even sites j ψ e).Commutes U θ z := (R.exists_scalar even p m).imp fun _ ⟨jets, c⟩ =>
  ⟨jets, ⟨p, steady_mem m, fun _ => NearSectionPair.commute_steady .., c.2, sites ▸ c.3, jets.isUnit even m unit, fun p e => jets.2 p e⟩,
    fun _ => ⟨p, c.2, sites ▸ c.3, fun p e x => (c.4 p e x).imp fun _ h _ _ l o => h l (o.mono (Set.subset_univ _))⟩⟩

set_option maxHeartbeats 800000 in
theorem comparison_change_exchange [Consts Y.C E] [Serves Y.C E] {S₁ : Exchange Y.C E} {T₁ : NearSectionPair (Y := side.toOver) K₁ S₁} (e : ∀ x, T₁.ι (j x) = T'.ι x) (deg : T₁.toDegrees = T'.toDegrees) {μ δ}
    {Q : Boxed Y.C E} (h : T₁.IsBoxed flat θ μ Q y) {C : Reduction (Up E)} (power : Q.HasPower C.ρ) (large : 2 * |θ.2 - μ| < δ) :
    (R.wider even sites j T₁.ι e).MatchesCellLattice C (side.toOver.steady y) θ μ δ := fun α β γ _ _ _ x z mx mz => by
  have key {β : Type} [Fintype β] (x : Matrix α β (Up E)) : ∃ (π : I → Matrix α α Q.ring) (p : Matrix α α C.ring), Projects (Y := side.toOver) (T₁.ι ·.1) π (x.map (up T₁.ι)) ∧
      C.red x = Mx.img (p.map C.ρ) ∧ p.map C.ring.subtype = limitMatrix (π · |>.map Q.ring.subtype) := by
    obtain ⟨π, w, reg, eq, -⟩ := power.exists_proj x
    obtain ⟨p, val, -⟩ := power.lim π
    have : limitMatrix (fun q => (π q).map (T₁.ι ·.1)) = x.map (up T₁.ι) * w.map (up T₁.ι) :=
      .trans (Matrix.ext fun i k => (up_mk T₁.ι _).symm.trans (congrArg _ (congrFun₂ eq i k).symm)) (Matrix.map_mul (f := (up T₁.ι).toRingHom))
    exact ⟨π, p, ⟨(congrArg (· * _) this).trans (by simpa only [Matrix.map_mul] using! congrArg (·.map (up T₁.ι).toRingHom) reg), (congrArg Mx.rk this).trans_le (Mx.rk_mul_le_left ..)⟩,
      Reduction.red_of reg (val.trans eq.symm), val⟩
  have lim {β : Type} [Fintype β] {π : I → Matrix α β Q.ring} {p : Matrix α β C.ring} (e : p.map C.ring.subtype = limitMatrix (π · |>.map Q.ring.subtype)) :
      Tendsto (fun q => Mx.rk ((π q).map Q.ρ)) tripleUltrafilter (𝓝 (Mx.rk (p.map C.ρ))) := let ⟨_, k, t⟩ := power.lim π; Matrix.map_injective C.ring.subtype_injective (k.trans e.symm) ▸ t
  obtain ⟨⟨π, p, proj, red, val⟩, π', p', proj', red', val'⟩ := And.intro (key x) (key z)
  replace lim : Tendsto (fun q => (Rk (Mx.img ((π q).map Q.ρ)) (Mx.img ((π' q).map Q.ρ))).toReal) tripleUltrafilter (𝓝 (xs (C.red x) (C.red z))) := by
    simp only [red, red', xs, toReal_rank_img_eq_rank_sub, ← Matrix.fromCols_map]
    exact (lim (Matrix.ext fun i => Sum.rec (congrFun₂ val i) (congrFun₂ val' i))).sub (lim val')
  filter_upwards [eventually_ge_atTop 0, eventually_all.2 fun i => eventually_all.2 (mx i), eventually_all.2 fun i => eventually_all.2 (mz i)] with u u0 mx mz
  obtain ⟨N, main⟩ := h.exists_follows u0 (sub_pos.2 large)
  rw [deg, add_sub_cancel] at main
  refine eventually_atTop.2 ⟨N, fun m more => eventually_atTop.2 ⟨N, fun s high => (main m more s high).mono fun p k => ?_⟩⟩
  obtain ⟨a, b⟩ := k (z := x.map (up T₁.ι)) (z' := z.map (up T₁.ι)) mx mz proj proj' lim
  have move {A B : Submodule (Up Y.C)ᵐᵒᵖ (α → PermutationTwist S.γ (flat.mod.obj (T'.deg (p, s))))} {A' B' : Submodule (Up Y.C)ᵐᵒᵖ (α → flat.mod.obj (T'.deg (p, s)))}
      (a : ∀ v, v ∈ A ↔ @id (α → flat.mod.obj _) v ∈ A') (b : ∀ v, v ∈ B ↔ @id (α → flat.mod.obj _) v ∈ B') : xs A B = (Rk A' B').toReal := congrArg ENNReal.toReal <|
    .trans (Free.Rk_transport (.refl (Up Y.C)) (N := α → PermutationTwist S.γ (flat.mod.obj (T'.deg (p, s)))) (M := PermutationTwist S.γ (α → flat.mod.obj (T'.deg (p, s)))) (PermutationTwist.pi ..) (fun _ _ => rfl) (by exact a) (by exact b))
      (PermutationTwist.Rk_sub S.γ A' B')
  have same {β : Type} [Fintype β] (x : Matrix α β (Up E)) (v) : v ∈ (R.wider even sites j T₁.ι e).reduced (side.toOver.steady y) θ m x u (p, s) ↔
      @id (α → flat.mod.obj _) v ∈ T'.reduced flat (side.toOver.steady y) θ m (x.map (up T₁.ι)) u (p, s) := by
    have k (t) : (R.wider even sites j T₁.ι e).block x u ((p, s) + m • θ) t = blocks (Free.act flat _ _ <| x.map (up T₁.ι) · ·) t :=
      funext fun i => (blocks_apply ..).trans (blocks_apply (Free.act flat _ _ <| x.map (up T₁.ι) · ·) t i).symm
    rw [Plane.reduced, Degrees.reduced, Submodule.mem_sup, Submodule.mem_sup]
    exact ⟨fun ⟨a, ⟨t, e⟩, b⟩ => ⟨a, ⟨t, (k t).symm.trans e⟩, b⟩, fun ⟨a, ⟨t, e⟩, b⟩ => ⟨a, ⟨t, (k t).trans e⟩, b⟩⟩
  refine ⟨?_, (move (A' := ⊤) (fun _ => .rfl) (same z)).trans_le (b.trans_eq ?_)⟩
  · exact le_of_eq_of_le (congrArg₂ (|· - ·|) (move (same x) (same z)) (by ring)) (a.trans_eq (by ring))
  · rw [rk_hom]; ring

end NearSectionPair.Trivial

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {P : Type} {d : ℕ} [FormsAsCovers.Graph.Meets d P] {𝓣 : F.Two} {S : Set (Op F.lin)} {W : Counted P} {H : Marked F W} {B : Diagonal.Base 𝓣 S}
  {A : W.Atlas} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull}

set_option maxHeartbeats 1600000 in
theorem IsBase.wider_hasPencils (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K) {E : Type} [OpField E]
    {T' : NearSectionPair (Y := side.toOver) K₁ Λ.exchange} (R : T'.Trivial flat) (even : T'.IsEven flat) (sites : T'.reserved = (h.baseComparison₂ U Λ dom).reserved) (free : T'.free = (h.baseComparison₂ U Λ dom).free)
    (big : 0 < X₁.vol (T'.deg 1)) (ι : U.F →ₒ E) (ψ eq) (halves : ∀ j (t : ℚ), 0 < t → ∃ (u : _) (n : ℕ) (φ : X₁.E n), HasMatrices H B A (t • H.half j) u ∧
      (∀ p, (T'.deg (axis j t)).1 p = max 0 (X₁.val n p φ)) ∧ Tendsto (T'.ι <| U.hom <| u ·) Variety.late (side.toOver.nearby (X₁.val n · φ))) :
    Plane.HasPencils (T := h.baseComparison₂ U Λ dom) (R.wider even sites ι ψ eq) := fun t p => nonempty_prod.2 <| Fin.forall_fin_two.1 fun j =>
      show Nonempty (Plane.Pencil (T := h.baseComparison₂ U Λ dom) _ (axis j t)) by
  obtain ⟨⟨n, m⟩, ⟨K₀, -, low⟩, u, n', φ', k, e', near⟩ := And.intro h.units (And.intro h.exists_big (halves j t p))
  have t0 := (Rat.cast_pos (K := ℝ)).2 p
  have : Serves Y.C U.F := inferInstance
  have cv : Limit.IsConvex (X₁.val n' · φ') := Divisors.unit_mem (X₁.unit n' φ')
  obtain ⟨φ, x, mono, mono', e⟩ : ∃ (φ : A.model.E n) (x : _), (h.baseComparison U Λ low).IsMonomial φ x ∧ T'.IsMonomial φ' x ∧ ∀ p, poles H (axis j t) p = max 0 (A.model.val n p φ) := by
    have mem := Submodule.smul_mem _ t (m j)
    have := nearby_countable side.toOver (X₁.val n' · φ'); have := nearby_countable (f.under Y) (W.val · (t • H.half j))
    obtain ⟨i, both, -⟩ := exists_seq_forall_of_frequently (p := fun _ => True) ((Frequently.of_forall fun _ => trivial).filter_mono (near.prodMk (k.tendsto n mem (f.under Y))).le_comap)
    rw [tendsto_comap_iff] at both
    obtain ⟨ℓ, mirror, top⟩ := ((R.eventually_slow even big cv (x := (U.hom <| u <| i ·)) (fun _ => k.fixes _ U.change Λ Set.subset_union_left) both.fst T'.off_free).and
      (eventually_countable_forall.2 fun n => Yoneda.eventually_slow ((eventually_ge_atTop n).mono fun _ l => .of_forall fun _ => l))).exists
    replace both := both.comp (tendsto_atTop.2 top)
    have unit := (Pi.isUnit_iff.2 fun q => (k.isUnit (i (ℓ q))).map U.hom).map mk₃
    exact ⟨⟨_, mem⟩, _, ⟨unit, (congrArg (Λ.exchange.IsMirrored <| QuaternionForms.move · _) free).mp mirror, (mem_wideSec (Divisors.unit_mem (A.model.unit n ⟨_, mem⟩))).2
      ⟨_, (up_mk ..).symm, both.snd.congr fun _ => (U.same _).symm⟩⟩, ⟨unit, mirror, (mem_wideSec cv).2 ⟨_, (up_mk ..).symm, both.fst⟩⟩, fun p =>
        .trans (by fin_cases j <;> simp [poles, axis, mul_max_of_nonneg _ _ t0.le, max_comm]) (congrArg _ (Val.map_rat (W.val p) t (H.half j)).symm)⟩
  have pos : 0 ≤ axis j t := by fin_cases j <;> simp [axis, Prod.le_def, p.le]
  have sec := unit_mem side.toOver fun p => le_sup_right.trans (e' p).ge
  obtain ⟨z, jets, scalar, commutes⟩ := R.exists_wider even sites ι ψ eq pos (.of_mul_eq_one (Products.Lat.unit _ (-φ')) (by simp [← Products.Lat.unit_add])) sec
  specialize commutes .univ
  obtain ⟨y, eq⟩ := scalar.unit.map (Yoneda.up U.ι)
  have mem : y.1 ∈ (f.under Y).wideSec (A.model.val n · φ) := by
    obtain ⟨ν, poly, rfl⟩ := mono'.jets_eq (v := 0) even big ⟨le_rfl, pos⟩ (unit_mem _ (by simp)) sec jets
    obtain ⟨g, e⟩ := exists_move_eq T'.free x
    rw [eq, map_mul, e, map_smul]
    exact wideSec_mono (fun _ => by simp [poles]) ((f.under Y).wide.mul (smul_mem_wideSec (Divisors.unit_mem (A.model.unit n φ)) g mono.mem) ((h.baseComparison U Λ low).poly_mem le_rfl poly))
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

end FormsAsCovers.Summit.Prime.Yoneda
