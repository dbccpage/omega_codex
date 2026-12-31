import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Saturation

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing Topology Real Products.Union FormsAsCovers.Hall.Angles FormsAsCovers.Hall.Angles.Regular HeartRankSequence.Space
open Filter hiding principal map comap pi
open GenericFibreTheory.Rational (toQuot)
open Order.Ideal (principal)
variable {ι κ : Type} [Fintype κ] {T : HeartRankSequence ι} {r : ℕ} {s : Setting r} {τ : Stability s.D}

theorem sum_le_rank (F : Hall.Angles.RankFn s.D) {A B : κ → s.D} (f : ∀ i, A i ⟶ B i) : ∑ i, F.r (f i) ≤ F.r (biproduct.map f) := by
  classical
  suffices ∀ S : Finset κ, ∑ i ∈ S, F.r (f i) ≤ F.r (biproduct.map fun i => if i ∈ S then f i else 0) by simpa using this .univ
  intro S
  induction S using Finset.induction with
  | empty => simp
  | insert i S no ih =>
    have := F.frobenius (biproduct.map fun j => if j ∈ S then 𝟙 (A j) else 0) (biproduct.map fun j => if j ∈ insert i S then f j else 0) (biproduct.π _ i)
    have e : (biproduct.map fun j => if j ∈ S then 𝟙 (A j) else 0) ≫ (biproduct.map fun j => if j ∈ insert i S then f j else 0) = biproduct.map fun i => if i ∈ S then f i else 0 :=
      biproduct.hom_ext _ _ fun j => by by_cases m : j ∈ S <;> simp [m]
    rw [reassoc_of% e, e, biproduct.map_π, biproduct.map_π, ite_eq_right no, ite_eq_left (Finset.mem_insert_self ..), comp_zero, F.zero] at this
    rw [Finset.sum_insert no]; linarith [show F.r (f i) ≤ F.r (biproduct.π A i ≫ f i) from F.le_of_right (biproduct.ι A i)]

theorem mass_sum_le (τ : Stability s.D) (A : κ → s.D) : τ.mass (⨁ A) ≤ ∑ i, τ.mass (A i) := by
  have := MeasureTheory.integral_mono (τ.integrable_rk (⨁ A)) (MeasureTheory.integrable_finsetSum .univ fun i _ => τ.integrable_rk (A i)) fun θ => by
    simpa using (τ.rankFn θ).dim_biproduct_le A
  simpa [MeasureTheory.integral_finsetSum _ fun i _ => τ.integrable_rk (A i), τ.integral_rk, ← Finset.mul_sum] using this

theorem dim_le_rank {Z C : s.D} {i : Z ⟶ C} {p : C ⟶ Z} (t : IsTri i p) (h : τ.Between (-(π / 2)) (π / 2) C) : (τ.rankFn 0).dim C = 2 * (τ.rankFn 0).r (p ≫ i) := by
  obtain ⟨b, -, w⟩ := τ.exists_between Z
  obtain ⟨n, l⟩ := exists_nat_ge (b / π)
  rw [div_le_iff₀ pi_pos] at l
  replace w : τ.Between (-(π / 2) - n * π) (π / 2 + n * π) Z := w.mono
  clear l
  induction n with push_cast at w
  | zero => rw [← (τ.rankFn 0).exact t, RankFn.comp_inj _ _ (rank_of_above t w.1), rank_of_above t w.1, rank_of_below' t w.2, two_mul]
  | succ n ih => have := mul_nonneg n.cast_nonneg pi_pos.le; exact ih ⟨t.isExt.above₁ h.1.mono w.1, t.isExt.below₃ w.2 h.2.mono⟩

theorem mapBiproduct_π {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] (F : C ⥤ D) [F.Additive] (X : κ → C) (i) :
    (F.mapBiproduct X).hom ≫ biproduct.π _ i = F.map (biproduct.π X i) := biproduct.lift_π (f := F.obj ∘ X) _ i

theorem natural_matrix {F : κ → s.D ⥤ s.D} (δ : ∀ i j, F i ⟶ F j) {X Y} (f : X ⟶ Y) :
    biproduct.map (F · |>.map f) ≫ biproduct.matrix (δ · · |>.app Y) = biproduct.matrix (δ · · |>.app X) ≫ biproduct.map (F · |>.map f) := by
  simp [biproduct.map_matrix, biproduct.matrix_map]

theorem Drops.exact {K u β} (h : Drops τ K u β) {X} {A B : Sat τ u X} (le : A.ι ≫ B.p = 0) {t : κ → ℚ} (m : ∀ i, t i ∈ Set.Icc 0 u) (δ : ∀ i j, s.T (t i) ⟶ s.T (t j))
    (half : ∀ Y, ∃ (Z : _) (i : Z ⟶ _) (p : _ ⟶ Z), IsTri i p ∧ p ≫ i = biproduct.matrix (δ · · |>.app Y)) {Z} {q : _ ⟶ Z} (tri : IsTri (biproduct.map fun i => (s.T (t i)).map A.ι) q) :
    ∑ i, (rowRank τ (t i)).r (B.ι ≫ A.p) ≤ 2 * (τ.rankFn 0).r ((biproduct.map (fun i => (s.T (t i)).map B.ι) ≫ biproduct.matrix (δ · · |>.app X)) ≫ q) := by
  obtain ⟨P, _, p, i, _, t₁, t₂, -, e, heart⟩ := h.exists_piece le
  obtain ⟨k, hk⟩ := tri.desc (biproduct.map fun i => (s.T (t i)).map A.p) (biproduct.hom_ext _ _ fun j => by simp [← Functor.map_comp, A.tri.zero])
  have a := sum_le_rank (τ.rankFn 0) fun j => (s.T (t j)).map p; have b := sum_le_rank (τ.rankFn 0) fun j => (s.T (t j)).map i
  rw [Fintype.sum_congr _ _ fun j => rank_of_below' (θ := 0) (t₁.map (s.T (t j))) (h.up (m j) A.below)] at a
  rw [Fintype.sum_congr _ _ fun j => rank_of_above (θ := 0) (t₂.map (s.T (t j))) (h.down (m j) B.above)] at b
  have eq : (biproduct.map fun j => (s.T (t j)).map B.ι) ≫ (biproduct.map fun j => (s.T (t j)).map A.p) =
    (biproduct.map fun j => (s.T (t j)).map p) ≫ biproduct.map fun j => (s.T (t j)).map i := biproduct.hom_ext _ _ fun j => by simp [← Functor.map_comp, e]
  obtain ⟨_, _, _, t₃, e'⟩ := half P
  grw [← (τ.rankFn 0).left _ k, Category.assoc, hk, natural_matrix δ, Category.assoc, eq, ← Category.assoc, ← natural_matrix δ,
    RankFn.comp_inj _ _ ((RankFn.le_src ..).antisymm ((RankFn.dim_biproduct_le ..).trans b)), RankFn.onto_comp _ ((RankFn.le_tgt ..).antisymm ((RankFn.dim_biproduct_le ..).trans a)),
    ← e', ← dim_le_rank t₃ (.biproduct fun j => heart _ (m j)), ← e]
  exact (Finset.sum_le_sum fun j _ => ((rowRank τ (t j)).left p i).trans ((RankFn.le_tgt ..).trans (by simp))).trans (a.trans (RankFn.le_tgt ..))

namespace HeartRankSequence.Space
attribute [local instance] Abelian.hasFiniteBiproducts
variable (P : κ → T.Space) {Q Q' Q'' : T.Space} {n : ι}

abbrev pi : T.Space where
  V n := .of _ (∀ i, (P i).V n)
  X n := ⨁ fun i => (P i).X n
  iso n := (toQuot _).mapIso (ModuleCat.biproductIsoPi fun i => (P i).V n).symm ≪≫ (toQuot _).mapBiproduct _ ≪≫ biproduct.mapIso (fun i => (P i).iso n) ≪≫
    ((T.S n).H.mapBiproduct fun i => (P i).X n).symm
  bounded := by
    choose C h using fun i => (P i).bounded
    exact ⟨∑ i, C i, (eventually_all.2 h).mono fun n l => (mass_sum_le ..).trans ((Finset.sum_le_sum fun i _ => l i).trans (Finset.sum_mul ..).ge)⟩

abbrev proj (i n) : (pi P).V n ⟶ (P i).V n := ModuleCat.ofHom (.proj (φ := fun i => (P i).V n) i)

theorem lifts_proj (i n) : Lifts (pi P) (P i) n (proj P i n) (biproduct.π _ i) := by
  simp only [Lifts, Iso.trans_hom, Iso.symm_hom, Category.assoc, ← mapBiproduct_π (T.S n).H, Iso.inv_hom_id_assoc, biproduct.mapIso_hom]
  erw [biproduct.map_π, reassoc_of% mapBiproduct_π (toQuot (T.k n)ᵐᵒᵖ) (fun i => (P i).V n) i]
  simp [← Functor.map_comp_assoc]

theorem Lifts.comp {φ ψ f g} (h : Lifts Q Q' n φ f) (k : Lifts Q' Q'' n ψ g) : Lifts Q Q'' n (φ ≫ ψ) (f ≫ g) := by unfold Lifts at *; simp [k, reassoc_of% h]
theorem Lifts.sum {φ : κ → _} {f : κ → _} (h : ∀ i, Lifts Q Q' n (φ i) (f i)) : Lifts Q Q' n (∑ i, φ i) (∑ i, f i) := by
  unfold Lifts at *; simp [Preadditive.sum_comp, Preadditive.comp_sum, h]

variable {P}
theorem Lifts.pi {φ f} (h : ∀ i, Lifts Q (P i) n (φ ≫ proj P i n) (f ≫ biproduct.π _ i)) : Lifts Q (Space.pi P) n φ f :=
  (cancel_mono ((T.S n).H.mapBiproduct fun i => (P i).X n).hom).1 <| biproduct.hom_ext _ _ fun i => by
    have := lifts_proj P i n; specialize h i; unfold Lifts at *
    generalize (Space.pi P).iso n = e at *
    simpa [Functor.mapBiproduct_hom, this] using h

def Sub.pi (A : ∀ i, (P i).Sub) : (Space.pi P).Sub := fun n => .pi .univ (A · n)

theorem ex_pi (A B : ∀ i, (P i).Sub) : ex (Sub.pi A) (.pi B) = ∑ i, ex (A i) (B i) :=
  tendsto_nhds_unique (tendsto_ex ..) ((tendsto_finsetSum _ fun i _ => tendsto_ex (A i) (B i)).congr fun n => by simp [term, Sub.pi, relLength_pi₂, Finset.sum_div])

abbrev Witness.pi (w : ∀ i, (P i).Witness) : (Space.pi P).Witness := ⟨fun n => biproduct.map fun i => (w i).y n, by
  choose C h using fun i => (w i).bounded
  exact ⟨∑ i, C i, (eventually_all.2 h).mono fun n l => (mass_sum_le ..).trans ((Finset.sum_le_sum fun i _ => l i).trans (Finset.sum_mul ..).ge)⟩⟩

theorem Shows.pi {A : ∀ i, (P i).Sub} {w} (h : ∀ i, Shows (A i) (w i)) : Shows (.pi A) (.pi w) := fun n _ q => by
  classical
  have single (i) : Lifts (P i) (Space.pi P) n (ModuleCat.ofHom (.single _ (fun i => (P i).V n) i)) (biproduct.ι (fun i => (P i).X n) i) := .pi fun j => by
    obtain rfl | ne := eq_or_ne i j
    · simp [Lifts, ← ModuleCat.ofHom_comp, LinearMap.proj_comp_single_same]
    · simp [Lifts, ← ModuleCat.ofHom_comp, LinearMap.proj_comp_single_ne _ _ _ _ ne.symm, ne]
  rw [Sub.pi, ← Submodule.iSup_map_single]
  refine (IsImage.iSup q).trans ((forall_congr' fun i => (h i n).map (single i) q).trans ⟨fun o => ?_, fun o i => ?_⟩)
  · simp only [Category.assoc] at o; simp [biproduct.map_eq, Preadditive.sum_comp, o]
  · simpa only [Category.assoc, ← Functor.map_comp_assoc, biproduct.ι_map, comp_zero] using (T.S n).H.map (biproduct.ι (fun i => (w i).Y n) i) ≫= o

def block (d : ∀ i j n, (P i).V n ⟶ (P j).V n) (n) : (pi P).V n ⟶ (pi P).V n := ModuleCat.ofHom (.pi fun j => (∑ i, proj P i n ≫ d i j n).hom)

end HeartRankSequence.Space

theorem Ray.fault (R : Ray T) {t : κ → T.Row} (d : ∀ i j n, (R.row (t i)).V n ⟶ (R.row (t j)).V n) (h : ∀ n, ∃ δ : ∀ i j, T.twist (t i) n ⟶ T.twist (t j) n,
      (∀ i j, Lifts (R.row (t i)) (R.row (t j)) n (d i j n) ((δ i j).app _)) ∧ ∀ Y, ∃ (Z : _) (i : Z ⟶ _) (p : _ ⟶ Z), IsTri i p ∧ p ≫ i = biproduct.matrix (δ · · |>.app Y))
    {I J} (hI : Wide I) (hJ : Wide J) (le : I ≤ J) (A N : ∀ i, (R.row (t i)).Sub) :
    ∑ i, ex (N i) (A i) - 2 * ex (push (block d) (.pi N)) (.pi A) ≤ ∑ i, (R.err (t i) I J +
      (2 * (ex (principal (A i)) (R.span _ I) + ex (R.span _ I) (principal (A i))) + 3 * (ex (principal (N i)) (R.span _ J) + ex (R.span _ J) (principal (N i))))) :=
  le_of_small (Fintype.card κ * 5) fun η p => by
  classical
  choose δ lifts half using h
  obtain ⟨_, h, low⟩ := Low.bot (P := R.P)
  obtain ⟨X, -, x, nX⟩ := R.exists_closed hI h low (.of_le bot_le) (Finset.univ.image t) p
  obtain ⟨Y, xy, -, nY⟩ := R.exists_closed hJ X.shows X.low (x.mono le_rfl (R.close_mono le)) (Finset.univ.image t) p
  choose a ha using fun i => (R.twist (t i) ⟨(X.X · |>.ι), X.bounded⟩).exists
  choose b hb using fun i => (R.twist (t i) ⟨(Y.X · |>.ι), Y.bounded⟩).exists
  have m (n) : Lifts _ _ n (block d n) (biproduct.matrix fun i j => (δ n i j).app (R.P.X n)) := .pi fun j => by
    rw [biproduct.matrix_π, biproduct.desc_eq]; exact .sum fun i => (lifts_proj (R.row <| t ·) i n).comp (lifts n i j)
  choose Z q tri using fun n => IsTri.cone (biproduct.map fun i => (T.twist (t i) n).map (X.X n).ι)
  have keeps := ((Shows.pi ha).push m).within (.pi ha) fun n => ⟨_, (natural_matrix (δ n) _).symm⟩
  have main := le_of_tendsto_of_tendsto' (tendsto_finsetSum .univ fun i _ => X.tendsto Y.shows Y.low (t i)) ((((Shows.pi hb).push m).ex (.pi ha) tri).const_mul 2) fun n => by
    rw [← Finset.sum_div, ← mul_div_assoc]; exact div_le_div_of_nonneg_right ((T.drops n).exact (xy n) (T.mem <| t ·) (δ n) (half n) (tri n)) (T.pos n).2.le
  have : ex (push (block d) (.pi b)) (.pi a) ≤ ∑ i, ex (b i) (N i ⊔ a i) + (ex (push (block d) (.pi N)) (.pi A) + ∑ i, ex (A i) (a i)) := by
    rw [← ex_pi, ← ex_pi]
    refine (ex_le_sup _ (push (block d) (.pi N)) _).trans (add_le_add (le_trans (Within.rfl.ex_le ?_) (shrinks_push (block d) ..)) (ex_triangle ..))
    rw [show Sub.pi (fun i => N i ⊔ a i) = .pi N ⊔ .pi a from funext fun n => by
      change Submodule.pi _ (fun i => N i n ⊔ a i n) = .pi _ _ ⊔ .pi _ _; simp only [← Submodule.iSup_map_single, Submodule.map_sup, iSup_sup_eq], (HeartRankSequence.Space.gc _).l_sup]
    exact Within.rfl.sup keeps
  have each (i) : ex (N i) (A i) - ex (R.span (t i) (principal Y.A)) (R.span _ (principal X.A)) + 2 * (ex (b i) (N i ⊔ a i) + ex (A i) (a i)) ≤ R.err (t i) I J +
      (2 * (ex (principal (A i)) (R.span _ I) + ex (R.span _ I) (principal (A i))) + 3 * (ex (principal (N i)) (R.span _ J) + ex (R.span _ J) (principal (N i)))) + 5 * η := by
    have u := R.span_eq _ X.shows X.low (ha i); have v := R.span_eq _ Y.shows Y.low (hb i)
    obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.intro (nX (t i) (by simp)) (nY (t i) (by simp))
    rw [Alike.rfl.ex_eq u] at a₂; rw [Alike.rfl.ex_eq v] at b₂
    have := ex_sup (b i) (N i) (a i); rw [sup_comm, ex_sup] at this
    rw [v.ex_eq u, Ray.err]
    linarith only [this, a₂, b₂, (u.2.trans a₁).eq, ex_mono (le_refl (N i)) (le_sup_left (a := b i) (b := a i)), ex_principal (N i) (A i), ex_principal (N i) (a i),
      ex_principal (N i) (b i), ex_principal (A i) (a i), ex_principal (b i) (a i), ex_near (principal (N i)) (R.span _ J) (principal (A i)) (R.span _ I),
      ex_near (R.span _ J) (principal (N i)) (R.span _ (R.close I)) (principal (a i)), ex_near (principal (N i)) (R.span _ J) (principal (b i)) (R.span _ (R.close J)),
      ex_near (principal (A i)) (R.span _ I) (principal (a i)) (R.span _ (R.close I)), ex_eq_zero (R.span_mono (t i) (R.le_close I)), ex_eq_zero (R.span_mono (t i) (R.le_close J)),
      ex_nonneg (principal (A i)) (R.span _ I), ex_nonneg (R.span _ I) (principal (A i)), ex_nonneg (R.span _ J) (principal (N i)),
      (v.2.trans b₁).eq, ex_near (principal (b i)) (R.span _ (R.close J)) (principal (a i)) (R.span _ (R.close I))]
  replace each := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  rw [Finset.sum_add_distrib (g := fun _ => 5 * η), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ] at each
  linarith only [each, this, main]

end FormsAsCovers.Summit.Products.Spans
