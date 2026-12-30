import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RoundTests.AgreementTheorem
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.SingleCell.LinearDensityLimit

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume
open FibreRefinement (LocalTestData)
open FormsAsCovers.Period.Over (extra)

variable {G : Main.Given} (𝕊 : Main.Scene G)

abbrev selfLink := (Total.Hom.refl 𝕊.T).link 𝕊.target.square.full 𝕊.target.square.full

abbrev tamed := chained 𝕊.T 𝕊.target.square.full

abbrev toSelf := (selfLink 𝕊).pull ∘ₗ lowering 𝕊.target.square.full

theorem lowering_cases (p : 𝕊.T.P) : (∃ q : (tamed 𝕊).Place, q.1 = p ∧ ∀ u, 𝕊.base.pull (lowering 𝕊.target.square.full u) p = u q) ∨
    ((𝕊.T.place p).1.det.val = 0 ∧ ∀ χ, extra (𝕊.T.place p).2 χ = 0) ∧ ∀ u, 𝕊.base.pull (lowering 𝕊.target.square.full u) p = 0 := by
  have null (z : 𝕊.base.val p = 0) : (𝕊.T.place p).1.det.val = 0 ∧ ∀ χ, extra (𝕊.T.place p).2 χ = 0 :=
    have e (φ χ) := (𝕊.T.val_lowExp 𝕊.target.square.full p φ χ).symm.trans (DFunLike.congr_fun z _)
    ⟨DFunLike.ext _ _ fun φ => by simpa using e φ 0, fun χ => by simpa using e 0 χ⟩
  by_cases a : 𝕊.base.size p = 0
  · exact .inr ⟨null (Counted.Base.val_zero a), fun _ => Counted.Base.pull_zero a⟩
  obtain ⟨q, rfl⟩ : ∃ q : 𝕊.base.Place, q.1 = p := by revert a; exact 𝕊.base.cases p (fun q _ => ⟨q, rfl⟩) fun _ z => (absurd z ·)
  by_cases b : (tamed 𝕊).size q.1 = 0
  · exact .inr ⟨null (Counted.Base.val_zero (B := tamed 𝕊) b), fun _ => (Counted.Base.pull_val q).trans (Counted.Base.pull_zero (B := tamed 𝕊) b)⟩
  obtain ⟨r, e⟩ : ∃ r : (tamed 𝕊).Place, r.1 = q.1 := by revert b; generalize q.1 = p; exact (tamed 𝕊).cases p (fun q _ => ⟨q, rfl⟩) fun _ z => (absurd z ·)
  exact .inl ⟨r, e, fun u => (Counted.Base.pull_val q).trans ((congrArg ((tamed 𝕊).pull u) e).symm.trans (Counted.Base.pull_val r))⟩

theorem exists_twin (p : 𝕊.T.P) : ∃ q, 𝕊.T.place q = 𝕊.T.place p ∧ ∀ u, (Total.Hom.refl 𝕊.T).pull (𝕊.base.pull u) p = 𝕊.base.pull u q := by
  by_cases z : FormsAsCovers.Period.Over.val ((Total.Hom.refl 𝕊.T).surface.place (𝕊.T.place p)) = 0
  swap; exact ⟨_, (Total.Hom.exists_place _ p z).choose_spec.1, fun _ => dif_neg z⟩
  have null : (𝕊.T.counted.val p).comp 𝕊.base.hom.exp = 0 := AddMonoidHom.ext fun ψ => let ⟨φ, χ, e⟩ := 𝕊.T.exists_lowExp 𝕊.target.square.full ψ
    (e p).trans (by simpa [FormsAsCovers.Period.Over.val, Graph.Pair.val] using! congr($z ((0, φ), χ)))
  refine ⟨p, rfl, fun _ => (dif_pos z).trans (Counted.Base.pull_zero (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun η η0 => ?_))).symm⟩
  obtain ⟨ε, pos, lt⟩ := exists_pos_mul_lt η0 (Graph.Meets.weak p)
  obtain ⟨Δ, poly, near⟩ := 𝕊.base.limit ε pos
  have zero : Δ 0 = 0 := by obtain ⟨s, h, rfl⟩ := poly; exact Finset.sup'_const h (0 : ℝ)
  simpa only [null, zero, sub_zero, zero_add] using (near p).trans ((mul_comm ..).trans_le lt.le)

theorem _root_.FormsAsCovers.Summit.Cover.Lies.null {P P₀ : Type} [Divisors P] [Divisors P₀] {c : P → Grand.Chain (Graph.base G.n)} {c₀ : P₀ → _} {Y : GaussianFoundations.Flow} {τ : P → (Y → ℝ) →ₗ[ℝ] ℝ} {ℓ p θ}
    (h : Summit.Cover.Lies c τ) (above : IsAbove c₀ c ℓ) (zero : ∀ u, ℓ u p = 0) (m : θ ∈ Summit.Cover.mild Y) : τ p θ = 0 := by
  obtain ⟨M, pos, le⟩ := Summit.Cover.exists_mild m
  have top : (fun t => M * Real.exp (t / 2 - |t|)) ∘ Y.pos ∈ Summit.Cover.mild Y := ⟨M, fun _ => (abs_of_pos (mul_pos pos (Real.exp_pos _))).le⟩
  exact abs_nonpos_iff.1 ((h.abs_le top le).trans_eq ((h.plain p (by fun_prop) top).trans ((congrFun (above.band _) p).symm.trans (zero _))))

variable {𝕊} {C : LieCover 𝕊.Λ} {L' : Lin} [World L'] [GaussianFoundations.Sheaves L'] [GaussianFoundations.Places L'] {R : Integers.Realisation C.cover L'} {S} {Fr}
  {X : Summit.Cover.Bands (n := Graph.base G.n) R C.labels S Fr fun p => (𝕊.T.place p).1.det} {ok} (low : 𝕊.T.AreLow X ok)

theorem further_mem (χ) : further (tamed 𝕊) χ ∈ Limit.units (Only (unitsWithPowersOfTwo 𝕊.target.square.full ⊤)) := ⟨Submodule.mem_sup_left ⟨χ, trivial, rfl⟩, (isLow_chained _).extra χ⟩

variable (𝕊) in
def twin (p : (selfLink 𝕊).base.Place) : 𝕊.T.P := (exists_twin 𝕊 p.1).choose

theorem place_twin (p) : 𝕊.T.place (twin 𝕊 p) = 𝕊.T.place p.1 := (exists_twin 𝕊 p.1).choose_spec.1

theorem toSelf_eq (u p) : toSelf 𝕊 u p = 𝕊.base.pull (lowering 𝕊.target.square.full u) (twin 𝕊 p) := (exists_twin 𝕊 p.1).choose_spec.2 _

theorem twin_unit (χ) : (fun p => extra (𝕊.T.place (twin 𝕊 p)).2 χ) ∈ Limit.units (selfLink 𝕊).base.Place := by simpa only [place_twin] using (isLow_link ..).extra χ

def baseBands : BandsOnBase (n := Graph.base G.n) R C.labels S (chainOf (selfLink 𝕊).base) :=
  have e : (fun p => (𝕊.T.place (twin 𝕊 p)).1.det) = chainOf (selfLink 𝕊).base := by simp only [place_twin]
  have h := X.obeys; have l := X.lies 𝕊.T.places.dets.fixed
  { X with
    order := (X.order <| twin 𝕊 ·)
    fibre := fun J p => X.base.fibre J (twin 𝕊 p)
    lies := e ▸ ⟨fun _ => l.1 _, fun _ => l.2 _, fun _ => l.3 _⟩
    obeys := e ▸ ⟨fun _ => h.1 _, fun J => (h.2 J).imp fun _ => .imp_right fun l _ => l _, fun J φ ψ d => (h.3 J φ ψ d).imp fun _ => .imp_right fun l _ => l _,
      fun J φ ψ d => (h.4 J φ ψ d).imp fun _ => .imp_right fun l _ => l _⟩
    thetas := e ▸ low.thetas (twin 𝕊) (Set.forall_mem_range.2 twin_unit)
    flat := fun J => let ⟨χ, k⟩ := low.fibre J; e ▸ Set.mem_of_eq_of_mem (funext fun _ => k _) (twin_unit χ) }

include low

theorem low_thetas : Summit.Cover.HasThetaClasses (P := Only (unitsWithPowersOfTwo 𝕊.target.square.full ⊤)) (chainOf (tamed 𝕊)) fun q : (tamed 𝕊).Place => X.order q.1 :=
  low.thetas (P' := Only (unitsWithPowersOfTwo 𝕊.target.square.full ⊤)) (fun q : (tamed 𝕊).Place => q.1) (Set.forall_mem_range.2 further_mem)

theorem low_fibre (J) : letI f (q : (tamed 𝕊).Place) := X.base.fibre J q.1
    InClass (P := Only (unitsWithPowersOfTwo 𝕊.target.square.full ⊤)) (chainOf (tamed 𝕊)) f (1, 0) ∧ X.base.fibre J = 𝕊.base.pull (lowering 𝕊.target.square.full f) := by
  obtain ⟨χ, e⟩ := low.fibre J
  refine ⟨⟨⟨⟨zero_le_one, le_rfl⟩, fun _ => X.base.fibre_nonneg J _⟩,
    Set.mem_of_eq_of_mem (funext fun q : (tamed 𝕊).Place => .trans (by simp [plane_apply, fast]) (e q.1)) (further_mem χ)⟩, funext fun p => ?_⟩
  obtain ⟨q, rfl, k⟩ | ⟨⟨a, b⟩, k⟩ := lowering_cases 𝕊 p <;> rw [k]
  have z := (congrFun (isAbove_over (ρ := id) 𝕊.target.square.full fun _ => id).poles.1 p).symm.trans (k _)
  exact (sub_eq_zero.1 ((e p).trans (b χ))).trans z

omit low in
theorem low_order (p) {θ} (m : θ ∈ Summit.Cover.mild _) : X.order p θ = 𝕊.base.pull (lowering 𝕊.target.square.full fun q => X.order q.1 θ) p := by
  obtain ⟨q, rfl, k⟩ | ⟨-, k⟩ := lowering_cases 𝕊 p <;> rw [k]
  exact (X.lies 𝕊.T.places.dets.fixed).null (isAbove_over (ρ := id) 𝕊.target.square.full fun _ => id) k m

theorem IsCoarse.all {F : CoverField 𝕊.L} {le : F.field ≤ _} {𝒩} (k : IsCoarse 𝕊.target.square.full le 𝒩) : IsCoarse (F := 𝕊.surface.F) 𝕊.target.square.full le_rfl ⊤ :=
  have sub : unitsWithPowersOfTwo 𝕊.target.square.full 𝒩 ≤ unitsWithPowersOfTwo 𝕊.target.square.full ⊤ := sup_le_sup_right (Submodule.map_mono le_top) _
  ⟨fun χ _ => ⟨_, Finsupp.mapDomain_id (v := χ) ▸ (Total.Hom.refl 𝕊.T).surface.agrees χ⟩, ⟨_, _, let l := X.lies 𝕊.T.places.dets.fixed; ⟨fun _ => l.1 _, fun _ => l.2 _, fun _ => l.3 _⟩,
    low_thetas low⟩, fun 𝔭 => ⟨(k.legs 𝔭).1, sub (k.legs 𝔭).2.1, (k.legs 𝔭).2.2⟩⟩

end FormsAsCovers.Summit.Fibres.Finer
