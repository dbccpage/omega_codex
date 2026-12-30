import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Gradings.Torus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AmalgamationClosure

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Summit.Line Filter Topology Transport

variable {P : Type} [Divisors P] {d n₀ : ℕ} {X : Model P d}

namespace Model.Over
variable (Y : X.Over)

def model : Model P d := { X with
  k := Y.K
  F := Y.F
  ground := Y.ground, algebra := Y.algebra, field := Y.field, consts := Y.consts, points := Y.points
  chart n := (X.chart n).map Y.change
  mono l := (X.mono l).imp fun _ => .imp_left fun h => ⟨fun φ => congrArg Y.change.hom (h.x φ),
    ((((X.chart _).change Y.change).tendsto_sections 0).comp h.base).congr fun _ => (congrArg _ (Set.image_id _)).trans (Set.image_id _).symm⟩
  vol_eq q := ((X.chart _).vol_map Y.change _).trans (X.vol_eq q) }

def toModel : X.Hom Y.model (· ∘ id) := ⟨⟨fun p => .inl ⟨p, fun _ => rfl⟩, id⟩, Y.change, fun _ => .id _, fun n => ⟨fun _ => rfl,
  ((((X.chart n).change Y.change).tendsto_sections 0).comp (X.mono (le_refl n)).choose_spec.1.base).congr fun _ => congrArg _ (Set.image_id _)⟩, fun _ _ => rfl,
    1, one_pos, fun _ => (one_mul _).ge⟩

end Model.Over

namespace Transport

variable (X) in
structure IsHardWithSpares : Prop where
  hard : RamanujanBound.IsHard (lin X.k)
  spare (n r m : ℕ) : HasCompanionCharts X n (RaysOnLines r m 0)

theorem Torus.exists_same (T : Torus X) {K : Type} [OpField K] (j : X.k →ₒ K) : ∃ Y : X.Over, (∀ p : ∀ K, OpField K → Prop, p K ‹_› → p Y.K Y.ground) ∧
    ∀ {n₀ p} {q : Chart Y.K Y.F (X.E n₀) d → ℕ → Prop}, T.HasCompanionCharts n₀ p → (∀ B e, p B e → q (B.map Y.change) e) → Transport.HasCompanionCharts Y.model n₀ q := by
  let _ : Algebra ℚ K := (j.toRingHom.comp (algebraMap ℚ X.k)).toAlgebra' fun q _ =>
    (Apart.of_fixed fun g => (map_smul j g _).symm.trans (congrArg j (RingHom.map_rat_algebraMap (MulSemiringAction.toRingHom 𝔖 X.k g) q))).commute
  obtain ⟨F, _, _, _, c₀, -⟩ := exists_change X.F j
  have R := Line.rational X.k X.F T.E
  have R' := Line.rational K F T.E
  obtain ⟨c, scalar, base⟩ : ∃ c : Change X.k X.F K R'.G, (∀ n ψ, ∃ a, c.hom ((X.chart n).x ψ) = emb F R'.G a * R'.x (T.exp n ψ)) ∧
      ∀ n, ∀ᶠ i in late, ∀ b ∈ (X.chart n).base i, ∃ a, c.hom b = emb F R'.G a * R'.x (T.weight n i b) := by
    obtain ⟨Δ, const, scalar, base⟩ := T.lift (emb X.F R.G) R.x R.fixed R.independent
    have key {f w} (h : Δ f = emb X.F R.G f * R.x w) : ∃ a, (R.lift R' c₀).hom (Δ f) = emb F R'.G a * R'.x w := ⟨_, by rw [h, map_mul, R.lift_hom_emb, R.lift_x]⟩
    exact ⟨(Change.same Δ fun a => (const a).trans (R.const a)).trans (R.lift R' c₀), fun _ _ => key (scalar ..), fun n => (base n).mono fun _ h b m => key (h b m)⟩
  let Y : X.Over := ⟨K, R'.G, c⟩
  refine ⟨Y, fun _ => id, fun {n₀ p q} ⟨S, w, e, same, all⟩ keep => ?_⟩
  have back := Function.leftInverse_invFun c.hom.injective
  have lift {G : Type} [OpField G] (j : R'.G →ₒ G) (t : AddChar S.E G) (fix : ∀ (g : 𝔖) φ, g • t φ = t φ) (free : FormsAsCovers.Cover.Model.Independent j t) : ∃ Δ : R'.G →ₒ G,
      (∀ a, Δ (emb K R'.G a) = j (emb K R'.G a)) ∧ ∀ {f v}, (∃ a, f = emb F R'.G a * R'.x v) → Δ f = j f * t (w v) := by
    have comm (φ s) : Commute (t φ) s := (Apart.of_fixed (fix · φ)).commute
    have both := independent_prod R'.independent free R'.commute comm
    obtain ⟨Δ, old, new⟩ := R'.exists_hom (j.comp (emb _ _)) ⟨fun ψ => t (w ψ) * j (R'.x ψ), by simp,
        fun _ _ => by simp only [map_add, AddChar.map_add_eq_mul, map_mul]; exact (comm ..).mul_mul_mul_comm ..⟩
      (fun g ψ => show g • (t (w ψ) * j (R'.x ψ)) = t (w ψ) * j (R'.x ψ) by rw [smul_mul', fix, ← map_smul j, R'.fixed])
      fun _ _ e inj => both (e := fun k => (w (e k), e k)) fun _ _ h => inj (congrArg Prod.snd h)
    refine ⟨Δ, fun a => R'.const a ▸ old _, fun ⟨a, e⟩ => ?_⟩
    rw [e, map_mul, map_mul, old, new, mul_assoc, ← comm]; rfl
  let S' : Grading Y.model n₀ := .mk S.E S.exp S.exp_eq (fun n i => S.weight n i ∘ Function.invFun c.hom) fun j t fix free => (lift j t fix free).imp fun Δ h =>
    ⟨h.1, fun n ψ => same.1 n ψ ▸ h.2 (scalar n ψ), fun n => (base n).mono fun i k => Set.forall_mem_image.2 fun b m =>
      (h.2 (k b m)).trans (congrArg (_ * t ·) ((same.2 ..).trans (congrArg _ (back b).symm)))⟩
  refine ⟨S', e, fun n l => ?_⟩
  obtain ⟨B, good⟩ := all n l
  refine ⟨⟨B.chart.map c, congrArg c.hom.toRingHom.toMonoidHom.compAddChar B.x, fun q => (B.chart.vol_map c _).trans (B.vol q),
    B.maps.imp fun m => .imp_right (((X.chart m).change c).tendsto_sections 0).comp, fun φ j => c.hom (B.unit φ j),
    fun φ => ((((X.chart n).change c).tendsto_sections 0).comp (B.narrow φ)).congr fun _ => Set.image_singleton,
    fun φ => (B.rank φ).congr fun _ => (c.hom.rank_map _).symm, fun U u => (B.cancel _ ((B.chart.change c).tendsto_sections 0 u)).imp fun t => .imp_right fun h =>
      h.mono fun i h Ψ Φ l => (h Ψ Φ l).mono fun j h => Set.mem_of_eq_of_mem ?_ (show c.hom '' _ ∈ U from h)⟩, keep _ _ good⟩
  have eq (ψ : X.E n) b (φ : S.E) : c.hom (ev ((X.chart n).x ψ * b) * od (ev (B.unit (S.exp n ψ + S.weight n i b + φ) j) * od (B.unit (-φ) j))) =
      ev (c.hom ((X.chart n).x ψ) * c.hom b) * od (ev (c.hom (B.unit (S.exp n ψ + S.weight n i (Function.invFun c.hom (c.hom b)) + φ) j)) * od (c.hom (B.unit (-φ) j))) := by
    simp only [back b, map_mul, map_ev, map_oddEmbedding]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨ψ, x, _, ⟨b, y, rfl⟩, φ, z, rfl⟩; exact ⟨_, ⟨ψ, x, b, y, φ, z, rfl⟩, eq ψ b φ⟩
  · rintro _ ⟨_, ⟨ψ, x, b, y, φ, z, rfl⟩, rfl⟩; exact ⟨ψ, x, _, ⟨b, y, rfl⟩, φ, z, (eq ψ b φ).symm⟩

theorem Torus.exists_over (T : Torus X) {K : Type} [OpField K] (j : X.k →ₒ K) : ∃ Y : X.Over, (Prime.IsFinal K → Prime.IsFinal Y.K) ∧
    ∀ {n₀ p} {q : Chart Y.K Y.F (X.E n₀) d → ℕ → Prop}, T.HasCompanionCharts n₀ p → (∀ B e, p B e → q (B.map Y.change) e) → Transport.HasCompanionCharts Y.model n₀ q :=
  (T.exists_same j).imp fun _ => .imp_left (· @Prime.IsFinal)

variable (X) in
theorem exists_final_power : ∃ Y : X.Over, (Prime.IsFinal Y.K ∧ Nonempty (UltraPower X.k late →ₒ Y.K)) ∧ (IsSpare X → HasTorus X → IsHardWithSpares Y.model) := by
  obtain ⟨K, _, power, final⟩ := Prime.exists_final (UltraPower X.k late)
  have j := power.comp (UltraPower.diag late)
  let good (K : Type) (_ : OpField K) := Prime.IsFinal K ∧ Nonempty (UltraPower X.k late →ₒ K)
  obtain ⟨T, h⟩ | no := em (HasTorus X)
  · obtain ⟨Y, a, b⟩ := T.exists_same j
    refine ⟨Y, a good ⟨final, ⟨power⟩⟩, fun spare _ => ⟨?_, fun n r m => b (h n r m 0) fun B e (k : HasRays r m B.variety e) => show HasRays r m _ e from ?_⟩⟩
    · exact spare.hard.map Y.change.j.toLin.toEmb
    · intro K' _ i Z b
      have a := B.change Y.change
      exact k (j := i.comp Y.change.j) Z ⟨b.hom.comp a.hom, fun _ => (congrArg b.hom (a.const _)).trans (b.const _), fun _ => (congrArg b.hom (a.x _)).trans (b.x _),
        b.H, b.κ, fun D n => (b.pad D n).trans ((congrArg _ (a.pad D n)).trans (Set.image_image ..)),
        fun V f Λ p => (Set.image_image b.hom a.hom V ▸ b.excess _ (f.image a.hom) Λ p :).trans (a.excess V f Λ p)⟩
  exact (Torus.exists_same (X := X) ⟨ℚ, 0, 0, fun j _ _ _ => ⟨j, by simp⟩⟩ j).imp fun _ h => ⟨h.1 good ⟨final, ⟨power⟩⟩, fun _ k => (no k).elim⟩

variable (X) in
theorem exists_final : ∃ Y : X.Over, Prime.IsFinal Y.K ∧ (IsSpare X → HasTorus X → IsHardWithSpares Y.model) := (exists_final_power X).imp fun _ => .imp_left And.left

end Transport

def Model.finalBaseChange (X : Model P d) : X.Over := (exists_final_power X).choose

theorem Model.isFinal (X : Model P d) : Prime.IsFinal X.finalBaseChange.model.k := (exists_final_power X).choose_spec.1.1

theorem Model.hasPower (X : Model P d) : Nonempty (UltraPower X.k late →ₒ X.finalBaseChange.model.k) := (exists_final_power X).choose_spec.1.2

theorem Transport.HasTorus.isRoofed (h : HasTorus X) (s : IsSpare X) : IsHardWithSpares X.finalBaseChange.model := (exists_final_power X).choose_spec.2 s h

end FormsAsCovers.Summit
