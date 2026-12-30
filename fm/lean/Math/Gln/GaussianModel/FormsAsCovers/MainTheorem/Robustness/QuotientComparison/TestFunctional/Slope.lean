import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.RoundedDirectImages
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.RankMultiple

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Link.Wide
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset Generic Fibres NumberField
open Grand.Limit (Divisors IsConvex)
open GaussianFoundations.Laurent (OpField)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Shear (tw)
open Summit.Model (blockRank)
variable {P P' ι : Type} [Divisors P] [Divisors P'] {d d' : ℕ} [NeZero d] [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {ρ : P' → P} {H : (convex P).Convex}
  {η ε : ℝ}

def Multiple {K K' : Type} [OpField K] [OpField K'] (S : Set (Deg H)) (w : ℝ) (V : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (U : GrMod (Y.all.deg H) (ModuleCat.{0} K'ᵐᵒᵖ)) : Prop :=
  ∀ ⦃α β : Type⦄ [Fintype α] [Fintype β] ⦃a : α → Deg H⦄ ⦃b : β → Deg H⦄ ⦃s : β → α → Y.Ring⦄, (∀ i, a i ∈ S) → (∀ j, b j ∈ S) → (∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) →
    blockRank V a b (fun j i => Y.all.of (b j - a i) (s j i)) = w * blockRank U a b fun j i => Y.all.of (b j - a i) (s j i)

theorem blockRank_twist {A K α β : Type} [Ring A] [OpField K] [Fintype α] [Fintype β] {F : Tests.Filtration (convex P') d' A} {H'} (f : Y.all.Map F H H')
    (M : GrMod (F.deg H') (ModuleCat.{0} Kᵐᵒᵖ)) (o) {a : α → Deg H} {b : β → Deg H} {s : β → α → Y.Ring} (m : ∀ j i, s j i ∈ Y.all.sec ↑(b j - a i)) :
    blockRank (f.res (M.twist o)) a b (fun j i => Y.all.of (b j - a i) (s j i)) =
      blockRank M (fun i => f.deg (a i) + o) (fun j => f.deg (b j) + o) fun j i => F.of (f.deg (b j) + o - (f.deg (a i) + o)) (f.ring (s j i)) := by
  simp only [add_sub_add_right_eq_sub]; exact blockRank_res f _ m

theorem multiple_twist {A K : Type} [Ring A] [OpField K] {F : Tests.Filtration (convex P') d' A} {H'} (f : Y.all.Map F H H') (M : GrMod (F.deg H') (ModuleCat.{0} Kᵐᵒᵖ)) (S o o') :
    Multiple S 1 (f.res ((M.twist o).twist o')) (f.res (M.twist (o' + o))) := fun α β _ _ a b s _ _ m => by
  rw [blockRank_res f _ m, blockRank_res f _ m, one_mul]
  exact congrArg₂ (fun (x : α → _) (y : β → _) => blockRank M x y fun j i => F.of (f.deg (b j) - f.deg (a i)) (f.ring (s j i)))
    (funext fun i => add_assoc (f.deg (a i)) o' o) (funext fun j => add_assoc (f.deg (b j)) o' o)

theorem Multiple.trans {K K' K'' : Type} [OpField K] [OpField K'] [OpField K''] {S : Set (Deg H)} {w w' U V W} (h : Multiple (Y := Y) (K := K) (K' := K') S w W V)
    (k : Multiple (K' := K'') S w' V U) : Multiple S (w * w') W U := fun _ _ _ _ _ _ _ a b m => by rw [h a b m, k a b m, mul_assoc]

theorem blockRank_into {A K α β : Type} [Ring A] [OpField K] [Fintype α] [Fintype β] {F : Tests.Filtration (convex P') d' A} [F.IsWhole] {H'} {Y' : X'.Over} (i : Into F H' Y')
    (f : Y.all.Map Y'.all H H') {n} (R : Cone K F n) (o) {a : α → Deg H} {b : β → Deg H} {s : β → α → Y.Ring} (p : ∀ k, IsConvex (f.deg (a k) + o).1) (q : ∀ j, IsConvex (f.deg (b j) + o).1)
    (m : ∀ j k, s j k ∈ Y.all.sec ↑(b j - a k)) : blockRank (f.res ((i.map.res R.module).twist o)) a b (fun j k => Y.all.of (b j - a k) (s j k)) =
      QuaternionForms.Mx.rk (Matrix.of fun (p : Σ j, Fin (n (f.deg (b j) + o))) (q : Σ k, Fin (n (f.deg (a k) + o))) => R.act _ _ (i.ring (f.ring (s p.1 q.1))) p.2 q.2) := by
  have mem j k : f.ring (s j k) ∈ Y'.all.sec ↑(f.deg (b j) + o - (f.deg (a k) + o)) := mem_shift (f.deg.map_sub .. ▸ f.mem (m j k)) o
  rw [blockRank_twist _ _ _ m, blockRank_res _ _ mem]
  exact R.blockRank_of p q fun j k => i.mem (mem j k)

theorem ground_line (s) : (Proper.ground (ρ := Prod.fst) X.toLine Y.line).ring s = (raise Y).ring (Diagonal.PartialClassEmbedding.ground Y s) := funext fun n => by
  obtain ⟨a, e⟩ := GaussianFoundations.Laurent.UltraPower.mk_surjective _ (s n)
  change GaussianFoundations.Laurent.UltraPower.map _ _ (GaussianFoundations.Laurent.UltraPower.map _ _ (s n)) = GaussianFoundations.Laurent.UltraPower.map _ _ (GaussianFoundations.Laurent.UltraPower.map _ _ (s n))
  simp only [← e, GaussianFoundations.Laurent.UltraPower.map_mk]
  exact congrArg _ (funext fun k => (Line.rational X.k X.F ℚ).lift_hom_emb _ Y.change (a k))

variable (Y) in
def _root_.FormsAsCovers.Summit.Robustness.Link.Proper.self : Proper X.self Y id :=
  ⟨⟨fun _ => .inl ⟨_, fun _ => rfl⟩, id⟩, Diagonal.PartialClassEmbedding.ground Y, Diagonal.PartialClassEmbedding.ground_mem Y, fun m => by
    have e : (Proper.ground (ρ := id) (.refl X) Y).ring = Diagonal.PartialClassEmbedding.ground Y := RingHom.ext fun s => funext fun n => by
      obtain ⟨a, e⟩ := GaussianFoundations.Laurent.UltraPower.mk_surjective _ (s n)
      change GaussianFoundations.Laurent.UltraPower.map _ _ (GaussianFoundations.Laurent.UltraPower.map _ _ (s n)) = GaussianFoundations.Laurent.UltraPower.map _ _ (s n)
      simp only [← e, GaussianFoundations.Laurent.UltraPower.map_mk]; rfl
    simpa only [e] using (Proper.ground (ρ := id) (.refl X) Y).proper m⟩

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit in
theorem multiple_times {Y' : X'.Over} {H' H''} (T : PolarisedCircleProduct Y' H' H'') (e : Proper Y Y' ρ) (e' : Proper Y Y'.line (ρ ∘ Prod.fst)) (ring : ∀ s, e'.ring s = (raise Y').ring (e.ring s))
    (m : H.1 ∘ ρ ∈ Deg H') (m' : H.1 ∘ ρ ∘ Prod.fst ∈ Deg H'') {G n M ι} {R : Weak.Rows Y'.C G n Y'.all.sec} (of : R.IsRowMatrixModel M ι)
    (smul : ∀ {a b : Deg H'} {s} (g : 𝔖), s ∈ Y'.all.sec ↑(b - a) → R.act a b (g • s) = GaussianFoundations.TestsBoundedBy.spare g • R.act a b s)
    (const : ∀ a c, R.act a a (Y'.const c) = ev (UltraPower.mk late c) • R.act a a 1) {S : Set (Deg H)} {o w}
    (good : ∀ c ∈ S, letI a := e'.deg m' c + o; slopes a = w ∧ G (T.mid a) ∧ IsLat Y'.C (M.obj (T.mid a)) ∧ tame M (T.mid a) = ⊤) :
    Multiple S (width T.L w) ((e'.map m').res ((T.times M).twist o)) ((e.map m).res (M.twist (T.mid o))) := fun α β _ _ a b s x y k => by
  rw [blockRank_twist _ _ _ k, blockRank_twist _ _ _ k]
  simp only [ring]
  refine blockRank_times smul const of T (a := fun i => e'.deg m' (a i) + o) (b := fun j => e'.deg m' (b j) + o) (s := fun j i => e.ring (s j i)) ?_ (fun j i => ?_) fun j i => ?_
  · rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩); exacts [good _ (x i), good _ (y j)]
  · rw [← map_sub, add_sub_add_right_eq_sub]; exact e.mem (k j i)
  rw [add_sub_add_right_eq_sub, ← ring]; exact e'.mem (k j i)

section
variable {D : Generic.Scale ι (Y.all.rich H)} {K K' : ι → Type} [∀ i, OpField (K i)] [∀ i, OpField (K' i)] [∀ i, Algebra ℚ (K i)] [∀ i, Algebra ℚ (K' i)]
  {V V' : ∀ i, GrMod (Y.all.deg H) (ModuleCat.{0} (K i)ᵐᵒᵖ)} {U : ∀ i, GrMod (Y.all.deg H) (ModuleCat.{0} (K' i)ᵐᵒᵖ)} {x y y' w w' : ι → ℝ}
  (u : D.Reads η (R := fun i => (K' i)ᵐᵒᵖ) U x) (onto : ∀ᶠ i in D.𝒰, IsOnto (U i) (D.κ i) (D.h i) (Generic.reach d)) (η0 : 0 ≤ η)
include u onto η0

theorem reads_multiple (v : D.Reads η (R := fun i => (K i)ᵐᵒᵖ) V y) (k : ∀ᶠ i in D.𝒰, w i ∈ Set.Icc 0 1 ∧ Multiple (D.rows i) (w i) (V i) (U i)) (pos : 0 < ε) :
    ∀ᶠ i in D.𝒰, |y i - w i * x i| ≤ Generic.Scale.slack d * η + ε := by
  have eq {K α β : Type} [OpField K] [Fintype α] [Fintype β] {V : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {a : α → Deg H} (b : β → Deg H) (s) (fin : ∀ i, elen (V.obj (a i)) ≠ ⊤) :
      Grand.ParametrisedFamilies.gauge _ (Generic.matrix V a b s).range ⊥ = .ofReal (blockRank V a b fun j i => s i j) := by
    refine (gauge_eq ..).trans (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ?_ (le_self_add.trans (QuaternionForms.Gauge.range_add_ker _ (Generic.matrix V a b s)).le))).symm
    rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, QuaternionForms.Gauge.pi]
    exact ENNReal.sum_ne_top.2 fun i _ => fin i
  obtain ⟨⟨_, _, -, p⟩, _, _, -, q⟩ := And.intro v u
  refine (k.and (v.same (c := 1) (c' := (w · |>.toNNReal)) u η0 pos ((k.and onto).mono fun i h => ?_) ((k.and (p.and q)).mono fun i ⟨k, p, q⟩ α β _ _ a b s m => ?_))).mono
    fun i h => by simpa [h.1.1.1] using h.2
  · exact ⟨⟨le_rfl, Real.toNNReal_le_one.2 h.1.1.2⟩, ⟨(one_mul _).le, mul_le_of_le_one_left η0 (max_le h.1.1.2 zero_le_one)⟩, h.2⟩
  have e := k.2 (fun i => (a i).2) (fun j => (b j).2) fun j i => Tests.Filtration.value_mem (m i j)
  simp only [Tests.Filtration.of_value (m _ _)] at e
  rw [eq _ _ fun i => p.1.finite (a i).2, eq _ _ fun i => q.1.finite (a i).2, e]
  exact ⟨_, ENNReal.ofReal_ne_top, one_mul _, (ENNReal.ofReal_mul k.1.1).symm⟩

theorem reads_slope (v : D.Reads η (R := fun i => (K i)ᵐᵒᵖ) V y) (v' : D.Reads η (R := fun i => (K i)ᵐᵒᵖ) V' y')
    (k : ∀ᶠ i in D.𝒰, w i ∈ Set.Icc 0 1 ∧ Multiple (D.rows i) (w i) (V i) (U i)) (k' : ∀ᶠ i in D.𝒰, w' i ∈ Set.Icc 0 1 ∧ Multiple (D.rows i) (w' i) (V' i) (U i)) (pos : 0 < ε) :
    ∀ᶠ i in D.𝒰, |y i - y' i - (w i - w' i) * x i| ≤ 2 * Generic.Scale.slack d * η + ε := by
  filter_upwards [reads_multiple u onto η0 v k (half_pos pos), reads_multiple u onto η0 v' k' (half_pos pos)] with i a b
  rw [abs_le] at a b ⊢
  constructor <;> linarith only [a.1, a.2, b.1, b.2]

end

variable {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n} {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ} {Z W V : P → ℝ}

theorem sums_iso {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {z ξ t} {Φ : Formula Z} {E F : (Y.all.axes H).Mod R} (h : Sums Y z Φ ξ t) (away : IsAway Y z E) (on : LiesOn Z E)
    (e : E ≅ F) : t E = t F := by
  obtain ⟨s, -, sum⟩ := h
  have eq := Tests.Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨e⟩
  rw [sum E away on, sum F (away_iso away e) (eq ▸ on), eq]

variable (d') in
theorem slope_eq (Φ : PullbackFormula Z pr f σ) {ζ : Summit.Exact.Class P} {υ C : P' → ℝ} (ext : Fibres.Extends pr W ζ f σ) (k : Summit.Exact.Pulls ρ)
    (U : Tests.Flat.IsUnits fun p => (pr (ρ p)).chain) (dV : V ∈ (whole P).Div) (le : V ≤ W ⊔ 0) (flat : IsConvex υ ∧ IsConvex (-υ)) (dC : C ∈ (whole P').Div) (pC : 0 ≤ C)
    (strict : ∀ p, ρ p ∈ sharp pr → 0 < C p → υ p ≤ max (V (ρ p)) 0) : ∃ S ∈ polars P',
    ∀ {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H} {ι : Type} {D : Generic.Scale ι (Y.all.rich H)} {z B ξ b c}, IsFiniteScale z B Φ ξ D b c →
    ∀ {X' : Summit.Model P' d'} {Y' : X'.Over} {H'} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (e : Proper Y Y' ρ) (m : H.1 ∘ ρ ∈ Deg H') {p a o : Deg H'}
      {Q : (Y'.all.axes H').Mod R} {Λ : ℝ} {j : ℕ}, H' ∈ S → SeesOnly Y' (e.deg m z) (ρ ⁻¹' sharp pr) → IsAmple (Y'.all.rich H') p →
      (Generic.kind Y' (e.deg m z) (e.deg m (j • B))).Has p Q → LiesOn C Q → (a - o).1 = Λ • (υ ⊔ 0) →
      Λ * hilbertTest H' d' (ζ.pull ρ) (Summit.Exact.point (V ∘ ρ) υ) (Fibres.derive _ (Tests.Cox.const d' 0) (ξ.rename (· ∘ ρ)) ((tw _ _ o).obj Q).obj.chi) =
        c * (D.t (e.cx m ((tw _ _ a).obj Q)) - D.t (e.cx m ((tw _ _ o).obj Q))) := by
  refine ⟨_, sums_slope d' (Φ.pull k U) (ext.pull k U) (div_comp k dV) (le <| ρ ·) flat dC pC strict, ?_⟩
  intro d _ X Y H ι D z B ξ b c h X' Y' H' R _ _ _ e m p a o Q Λ j slope sees am has on eq
  replace has := has_tw am has o
  obtain rfl := h.supportCondition
  have sums := e.sums Φ m k U h.within h.poly h.nonneg (h.sums R)
  have lies := (liesOn_iff_kills (g := e.deg m B) fun _ => Φ.eff.2 _).2 ⟨j, Generic.kills_iff.2 (has.kill _ rfl)⟩
  replace slope := slope (e.isPull.convex h.convex) (fun _ => h.nonneg _) sees sums (isAway_of am has) lies
    (by rw [LiesOn, ← twist_object]; exact (Tests.Sheaves.thick_liesOn _).twist _ on) eq
  linarith only [slope, sums_iso sums (away_tw (isAway_of am has) (a - o)) (by rw [LiesOn, ← twist_object]; exact (Tests.Sheaves.thick_liesOn _).twist _ lies)
    (show _ ≅ (tw _ _ a).obj Q from Tests.Mods.twAdd Q (by abel))]

variable (d') in
set_option maxHeartbeats 600000 in
theorem test_eq (Φ : PullbackFormula Z pr f σ) (k : Summit.Exact.Pulls ρ) (U : Tests.Flat.IsUnits fun p => (pr (ρ p)).chain) {ξ} (poly : ξ ∈ MvPolynomial.supported ℝ (whole P).Div) :
    ∃ S ∈ polars P', ∀ {d} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H} {ι : Type} {D : Generic.Scale ι (Y.all.rich H)} {z B b c}, IsFiniteScale z B Φ ξ D b c →
    ∀ {X' : Summit.Model P' d'} {Y₁ Y₂ : X'.Over} {H'} {A R : Type} [Ring A] [Ring R] [Algebra ℚ R] [BigLength R] {F : Tests.Filtration (convex P') d' A} [F.IsWhole] [HasNarrow F]
      (i₁ : Into F H' Y₁) (i₂ : Into F H' Y₂) (e₁ : Proper Y Y₁ ρ) (e₂ : Proper Y Y₂ ρ) (m : H.1 ∘ ρ ∈ Deg H') {p 𝒵 𝒱} {Q : (F.axes H').Mod R} {j : ℕ}, H' ∈ S →
      IsAmple (F.rich H') p → e₁.deg m z ∈ 𝒱 → j • e₁.deg m B ∈ 𝒵 → (kindOf F 𝒵 𝒱).Has p Q →
        ∀ a, D.t (e₁.cx m ((tw _ _ a).obj (i₁.cx Q))) = D.t (e₂.cx m ((tw _ _ a).obj (i₂.cx Q))) := by
  refine ⟨_, sums_eq d' (Φ.pull k U).1 (rename_mem poly fun _ => div_comp k), ?_⟩
  intro d _ X Y H ι D z B b c h X' Y₁ Y₂ H' A R _ _ _ _ F _ _ i₁ i₂ e₁ e₂ m p 𝒵 𝒱 Q j same am mz mB has a
  have sums {Y' : X'.Over} (e : Proper Y Y' ρ) := e.sums Φ m k U h.within h.poly h.nonneg (h.sums R)
  obtain rfl := h.supportCondition
  have loose := loose_tw am has.loose a
  replace has : (kindOf F 𝒵 𝒱).Has p ((tw _ _ a).obj Q) :=
    ⟨loose.thick, fun _ m => Generic.kills_iff.1 (Tests.Mods.kills_twist_obj.2 (Generic.kills_iff.2 (has.kill _ m))), loose.unit⟩
  have swap {Y' : X'.Over} (i : Into F H' Y') (e : Proper Y Y' ρ) : c * D.t (e.cx m (i.cx ((tw _ _ a).obj Q))) = c * D.t (e.cx m ((tw _ _ a).obj (i.cx Q))) := by
    have l := i.has_wideDirectImage has
    exact sums_iso (sums e) (isAway_of (Z := j • e₁.deg m B) (h := p) am ⟨l.thick, by rintro _ rfl; exact l.kill _ ⟨_, mB, rfl⟩, by rintro _ rfl; exact l.unit _ ⟨_, mz, rfl⟩⟩)
      ((liesOn_iff_kills (g := e.deg m B) fun _ => Φ.eff.2 _).2 ⟨j, Generic.kills_iff.2 (l.kill _ ⟨_, mB, rfl⟩)⟩) (Far.Line.direct_tw i.proper.axes a Q).some
  rw [← mul_right_inj' h.ne, ← swap, ← swap]
  exact same i₁ i₂ (z := e₁.deg m z) (B := e₁.deg m B) (e₁.isPull.convex h.convex) (fun _ => h.nonneg _) rfl mz mB am (sums e₁) (sums e₂) has

end FormsAsCovers.Summit.Robustness.Link.Wide
