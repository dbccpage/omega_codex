import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.PairValues
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.ThinWords

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations.Galois Maass Filter Topology 𝔸 FormsAsCovers.Blur.Gauss Lines GaussianFoundations.Lin.Sub
open GaussianFoundations hiding Spot red
open Far hiding res
open GaussianFoundations.Laurent (lin Op)
open FormsAsCovers.Blur.Contact (red mirror)
open FormsAsCovers.Blur.Dense (legFunctions)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {σ ι I : Type} [Finite ι] [Fintype σ] [DecidableEq σ] {β : Set (GL (Fin n) 𝔸)} {γ : GL (Fin n) 𝔸} {C R D η ε : ℝ}

theorem cost_defect_le_add_dist {K K' : Lin} [Tensor K] [Ranked K'] (φ : Spec K K') (z : 0 ≤ ε) {A C : K.Sub ι} {P B B' : K.Sub Unit} (a : exc ⊤ A ≤ 1) (i : Indep A B) (j : Indep A B') :
    cost φ ε A C P B' ≤ cost φ ε A C P B + (2 + ε) * dist B B' := by
  have d := dist_sup_add_inf (B.pow ι) (B'.pow ι) A
  rw [inf_comm, inf_comm _ A, dist_inf_pow_right i j, dist_pow, sup_comm, sup_comm _ A] at d
  have u := excess_triangle₄ (φ C) (φ (A ⊔ B.pow ι)) (φ (A ⊔ B'.pow ι)); have v := excess_triangle₄ ⊤ (φ P ⊔ φ B) (φ P ⊔ φ B'); have w := excess_triangle₄ ⊤ B' B
  grw [Spec.excess_spec_le _ (A ⊔ _), excess_le_dist₂ (A ⊔ _)] at u; grw [excess_sup_sup, excess_self₃, Spec.excess_spec_le, excess_le_dist₂ B] at v; grw [excess_le_dist₂ B', dist_comm] at w
  simp only [exc, top_sup_eq, rk_top] at a
  simp only [cost]; linarith [mul_le_mul_of_nonneg_left w z, mul_le_mul_of_nonneg_right a (dist_nonneg (x := B) (y := B'))]

theorem map_word {K K' : Lin} [Tensor K] [Tensor K'] (π : Point K K') {J : Type} {B : J → K.Sub Unit} {T : J → Set Site} (o : ∀ j, On (T j) (B j))
    (w : List (J × Equiv.Perm Site)) (d : (w.map fun l => l.2 '' T l.1).Pairwise Disjoint) : π (word w B) = word w (π <| B ·) := by
  induction w with
  | nil => exact π.map_bot
  | cons l w ih =>
    rw [List.map_cons, List.pairwise_cons, List.forall_mem_map] at d
    exact ((π.toPPoint ⊤).map_sup_of_indep trivial trivial (On.indep (On.image (o _) _) (on_word o w) (Set.disjoint_iUnion₂_right.2 d.1))).trans (congrArg₂ _ (π.map_perm ..) (ih d.2))

omit [Arith L] in
theorem tends_word (𝒰 : Ultrafilter I) {J : Type} (B : J → I → L.Sub Unit) [∀ j, HasLim (B j)] : ∀ w, Tends 𝒰 (fun i => word w (B · i)) (word w fun j => ulim 𝒰 (B j))
  | [] => by simpa using tends_ultralimit (𝒰 := 𝒰) fun _ => (⊥ : L.Sub Unit)
  | l :: w => .sup (by simpa using tends_ultralimit (𝒰 := 𝒰) fun i => perm l.2 (B l.1 i)) (tends_word 𝒰 B w)

variable (σ) in
theorem exists_letter {X : (Sht (matrices L) n).Sub Unit} {S : Set Site} (c : S.Countable) (o : On Sᶜ X) (e : FarFormula L n Unit) (θ : Pos) :
    ∃ B T, Disjoint S T ∧ Spells σ B (mirror L n (Sht.flow _ n θ.1.log X)) T (θ * (weight e.toLayout + 1)) (Sht.gap (mirror L n X) e) := by
  obtain ⟨B, T, h⟩ := exists_spells (σ := σ) (D := θ * (weight e.toLayout + 1)) (Sht.flow _ n θ.1.log (mirror L n X)) (e.scale θ.1.log) (by
    rw [weight_scale, Real.exp_log θ.2]; linarith [θ.2])
  obtain ⟨U, sub, u, x⟩ := On.exists_countable o
  obtain ⟨g, fix, off⟩ := exists_perm_disjoint u h.countable c (Set.subset_compl_iff_disjoint_left.1 sub)
  exact ⟨_, _, off, by simpa only [← SitedFieldEmbedding.map_perm, On.fixed x fix, Sht.gap_flow, Contact.mirror_flow] using h.perm g⟩

namespace Spells
variable {B : FarModel L n → L.Sub Unit} {X P : (Sht (matrices L) n).Sub Unit} {A Y : (Sht (matrices L) n).Sub ι} {T : Set Site} (h : Spells σ B (mirror L n X) T D η)
include h

theorem exists_tends {𝒰 : Ultrafilter I} {z t} : Converges 𝒰 z t → ∃ (π : Point _ (lin t.E)) (y : SitedFieldEmbedding _ (FieldUltrapower 𝒰 L)) (B' : _), IsLimit (z · |>.v) π ∧
    (∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), t.y X = π (y X) ∧ Tends 𝒰 (z · |>.read (val X)) (y X)) ∧ Tends 𝒰 (fun i => B (z i).T) B' ∧ On T B' ∧ dist (t.x X) (π B') ≤ η := by
  rintro ⟨π, y, x, Λ, e⟩
  have : HasLim fun i => B (z i).T := .of_on h.countable fun _ => h.on _
  exact ⟨π, _, _, Λ, fun X => ⟨(e X).1, tends_read y (hasValues_val X)⟩, tends_ultralimit _, on_ultralimit (.of_forall fun _ => h.on _), (e X).2 ▸ (Spec.dist_le ..).trans (h.near 𝒰 z x)⟩

theorem surrounds (θ : Pos) (z : 0 ≤ ε) (a : exc ⊤ A ≤ 1) (i : Indep A X) (o : On Tᶜ A) (small : η < exc ⊤ X / 8) (le : (2 + 3 / 2 * ε) * η ≤ ε / 2 * exc ⊤ X) :
    Surrounds {z | cost (z.v.depth θ).red (3 / 2 * ε) (z.read (val A)) (z.read (val Y)) (z.read (val P)) (B z.T) ≤ 0 ∧ 7 / 8 * exc ⊤ X ≤ exc ⊤ (B z.T)}
      {t | cost (red θ) ε (t.y A) (t.y Y) (t.y P) (t.x X) < 0} := fun 𝒰 _ t m c => by
  obtain ⟨π, y, B', Λ, e, b, on, near⟩ := h.exists_tends c
  have r : exc ⊤ (t.x X) = exc ⊤ X := by simp [exc]
  refine ((Tends.cost Λ θ _ (e A).2 (e Y).2 (e P).2 b (On.indep_compl on (y.on o)).symm).eventually_le_const ?_).and ((Tends.top.exc b).eventually_const_le ?_)
  · grw [← (e A).1, ← (e Y).1, ← (e P).1, cost_defect_le_add_dist _ (by positivity) (B := t.x X) (by simpa [exc] using a) (i.imp fun _ k => ⟨t.y.on k.1, t.x.on k.2⟩)
      (On.indep_compl (π.on on) (t.y.on o)).symm, near]
    simp only [Set.mem_ofPred, cost, r] at m ⊢; linarith
  have := neg_le_of_abs_le ((abs_rk_sub_le ..).trans near)
  simp only [exc, top_sup_eq, Emb.rk_eq, Spec.rk_eq, rk_top] at this small ⊢; linarith

theorem surrounds_miss (θ : Pos) (k : legFunctions _ n P) {c} (l : exc ⊤ (P ⊔ X) + η < c) (U) : Surrounds {z | (z.v.depth θ).miss (z.read (val P)) (B z.T) ≤ c} U := fun 𝒰 _ t _ c => by
  obtain ⟨π, y, B', Λ, e, b, -, near⟩ := h.exists_tends c
  refine ((Tends.miss Λ θ (e P).2 b).eventually_le_const (l.trans_le' ?_)).mono fun _ => (corank_eq_exc_top _).trans_le
  grw [← (e P).1, t.same k, excess_triangle₄ _ (red θ (t.x P) ⊔ red θ (t.x X)), excess_sup_sup, excess_self₃, Spec.excess_spec_le, excess_le_dist₂ (t.x X), near]
  rw [excess_top_map_sup, t.isContact.right θ]; simp [exc]

end Spells

theorem exists_shallow (k : IsCompact β) (θ : Pos) {f : FarPoint n → L.Sub Unit} {B : FarModel L n → L.Sub Unit} {c}
    (h : Surrounds {z | (z.v.depth θ).miss (z.read f) (B z.T) ≤ c} {t : Touch L n | t.label.1 ∈ β}) : ∃ x, ∀ γ C R θ', ∃ θ'' ≤ θ',
      ∀ᶠ b in batchFilter L σ (β ∩ FormsAsCovers.Blur.True.special n) γ C R, ∀ ω, PairMeetsCondition b x ω → (b.v.depth θ'').miss ((pair b ω).read f) (B (pair b ω).T) ≤ c := by
  refine (exists_pairs_near_contacts (σ := σ) k h).imp fun x h γ C R θ' => ?_
  obtain ⟨j, l⟩ := exists_nat_one_div_lt (div_pos θ'.2 θ.2)
  have (p) (ε : Root p) : ∃ e : Root p, e.depth = 1 / (j + 1) * ε.depth :=
    let ⟨e, h⟩ := IsAlgClosed.exists_pow_nat_eq ε.val j.succ_pos
    ⟨⟨e, (j + 1) * ε.order, by simp [ε.ne], by rw [pow_mul, h, ε.pow_eq]⟩, by simp [Root.depth, div_eq_mul_inv]; ring⟩
  choose e depth using this
  refine ⟨θ * ⟨1 / (j + 1), by positivity⟩, ((lt_div_iff₀' θ.2).1 l).le, (h γ C R _ ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩ (e _) depth).mono fun b h ω fair => ?_⟩
  rw [show b.v.depth _ = Spot.depth { b.v with ε := e _ b.v.ε } θ by simp only [Spot.depth, Spot.unit, depth, Positive.val_mul]; congr 1; ring]
  exact h ω fair

theorem exists_ultra {α Z : Type*} {Ω : α → Type*} {l : Filter α} (z : ∀ a, Ω a → Z) (F : ∀ a, Ω a → Prop) (P : Z → Prop) (h : ∃ᶠ a in l, ∃ ω, F a ω ∧ P (z a ω)) :
    ∃ 𝒰 : Ultrafilter Z, (∀ᶠ x in 𝒰, P x) ∧ ∀ Q : Z → Prop, (∀ᶠ a in l, ∀ ω, F a ω → Q (z a ω)) → ∀ᶠ x in 𝒰, Q x := by
  have : (comap Sigma.fst l ⊓ 𝓟 {a : Sigma Ω | F a.1 a.2 ∧ P (z a.1 a.2)}).NeBot := frequently_iff_neBot.1 (frequently_comap.2 (h.mono fun b ⟨ω, k⟩ => ⟨⟨b, ω⟩, rfl, k⟩))
  obtain ⟨𝒰, le⟩ := @Ultrafilter.exists_le _ _ this
  exact ⟨𝒰.map fun a : Sigma Ω => z a.1 a.2, le (eventually_inf_principal.2 (.of_forall fun _ => And.right)), fun Q k => le (eventually_inf_principal.2 ((k.comap _).mono fun a k m => k _ m.1))⟩

theorem exists_inner (card : Fintype.card σ + 1 = frank n) (m : γ ∈ linearGL n) {x} {P : Datum L n → Prop} (h : ∃ᶠ b in batchFilter L σ β γ C R, ∃ ω, PairMeetsCondition b x ω ∧ P (pair b ω)) :
    ∃ (𝒰 : Ultrafilter (Datum L n)) (E : Type) (_ : QuaternionForms.VField E) (π : Point (FieldUltrapower 𝒰 L) (lin E)) (y : SitedFieldEmbedding (Sht (matrices L) n) (FieldUltrapower 𝒰 L)), IsLimit Datum.v π ∧ (∀ᶠ z in 𝒰, P z) ∧
      (∀ Q : Datum L n → Prop, (∀ᶠ b in batchFilter L σ β γ C R, ∀ ω, PairMeetsCondition b x ω → Q (pair b ω)) → ∀ᶠ z in 𝒰, Q z) ∧
      (∀ {ι : Type} [Finite ι] {X : Lin.Sub _ ι} {f}, Sht.HasValues X f → Tends 𝒰 (·.read f) (y X)) ∧
      ∀ (θ) {ι : Type} [Finite ι] (X Y : Lin.Sub _ ι), legFunctions _ n X → legFunctions _ n Y → exc (red θ (π (y X))) (red θ (π (y Y))) = exc X Y := by
  obtain ⟨𝒰, good, all⟩ := exists_ultra (α := Batch L σ β γ C R) (Ω := fun b => Pair b) (fun b ω => pair b ω) (fun b ω => PairMeetsCondition b x ω) P h
  have t : Tendsto Datum.y 𝒰.toFilter (generic (matrices L) n) := fun U u => all (·.y ∈ U) ((eventually_left (P := (· ∈ U)) card u).mono fun _ k ω _ => k ω.1)
  have : Unbounded 𝒰.toFilter := ⟨_, tendsto_nat_floor_atTop.comp (tendsto_density.comp ((Far.tendsto_lattice _).comp t))⟩
  obtain ⟨E, _, π, Λ⟩ := exists_isLimit 𝒰 Datum.v
  obtain ⟨y, tends⟩ : ∃ y : SitedFieldEmbedding (Sht (matrices L) n) (FieldUltrapower 𝒰 L), ∀ {ι : Type} [Finite ι] {X : Lin.Sub _ ι} {f}, Sht.HasValues X f → Tends 𝒰 (·.read f) (y X) :=
    ⟨(gen_of_tendsto t Datum.ξ).emb, fun v => tends_values t _ v⟩
  refine ⟨𝒰, E, inferInstance, π, y, Λ, good, all, tends, fun θ _ _ X Y a b => ?_⟩
  refine tendsto_nhds_unique (Tends.tendsto_excess_reduction Λ θ (tends (hasValues_val X)) (tends (hasValues_val Y))) (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)
  simp only [Metric.mem_closedBall, Real.dist_eq]
  refine all _ ?_
  filter_upwards [eventually_exact card m a b (hasValues_val X) (hasValues_val Y) θ p] with b k ω _
  simp only [Batch.value] at k; dsimp only [pair, Datum.read]
  exact k ω.1

end FormsAsCovers.Blur.Thick.Slides
