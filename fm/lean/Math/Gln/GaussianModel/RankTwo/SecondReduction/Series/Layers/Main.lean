import Gln.GaussianModel.RankTwo.SecondReduction.Series.Layers.FibreValuations
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Gauss.Jets

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations hiding red
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Planes Gauss Orbits

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Q : Square Θ} {W : AllFields τ L}
  {Φ : HugePrime Q W} [Φ.Generates] {S T : Set Site} {ι : Type} [Finite ι]

theorem exists_reached {K : Lin} [Tensor K] [ValuedField K] {N : SubField K} (φ : Ratios → Shared Φ.Star S N) (c : S.Countable) {P : Ratios → Class Φ.Star}
    (com : ∀ u, Commuting S (P u)) : ∃ F : SubField K, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, On Sᶜ X → (F X ↔ off S N X ∧ Φ.Reached P (φ · X)) := by
  have top {ι : Type} [Finite ι] : Φ.Reached P fun _ => (⊤ : Φ.Star.Sub ι) := .const (isBounded_of_bounded Φ.bounded.top) c (Class.top _) fun u => (com u).off
  refine exists_subField c (P := (off S N).sep (fun X => Φ.Reached P (φ · X)) (by simpa using @top) (fun _ _ x y a b => by simpa [x, y] using a.inf_comap b 1)
    (fun f _ x a => by simpa [x] using a.map f) fun f _ x a => by simpa [x] using top.inf_comap a f) (fun ι _ => IsSeqClosed.isClosed fun A X h t => ?_)
    fun ι _ g X f x => ⟨off_perm f x.1, by simpa only [(φ _).map_perm f x.1] using Reached.copy x.2 fun u _ _ _ => (com u).copy f⟩
  have x : off S N X := (N.closed.inf (On.closed _)).of_tendsto t (.of_forall fun n => (h n).1)
  exact ⟨x, Reached.of_tendsto (fun n => (h n).2) fun u => ((φ u).tendsto_iff (.of_forall fun n => (h n).1) x).2 t⟩

variable (Φ) in
def ExactOn (M : Ratios → Φ.Star.Mod ι) : Prop := (∃ R, Φ.Exact R ∧ ∀ u : Ratios, R u = M u) ∧ ∀ u, (Maass.old Φ.consts).mods (M u)

theorem isBallClosedClass_exactOn : IsBallClosedClass fun M => Φ.ExactOn M where
  top := ⟨⟨_, .ball le_rfl, fun _ => rfl⟩, by simp⟩
  inf p l := fun ⟨⟨_, r, a⟩, m⟩ ⟨⟨_, s, b⟩, n⟩ => ⟨⟨_, r.inf s p.le, fun u => by simp [a, b, l]⟩, fun u => Class.inf _ (m u) (n u)⟩
  map f _ p := fun ⟨⟨_, r, a⟩, m⟩ => ⟨⟨_, (r.map f).sup (.ball p.le), fun u => by simp [a]⟩, fun u => Class.sup _ (Class.map _ (m u)) (by simp)⟩
  comap f _ p l := fun ⟨⟨_, r, a⟩, m⟩ => ⟨⟨_, r.comap f p.le, fun u => by simp [a, l, inf_comm]⟩, fun u => Class.inf _ (Class.comap _ (m u)) (by simp)⟩

theorem Generator.reductionsMemClass_graph_generator {C ρ} (β : Φ.Generator C ρ S) : ReductionsMemClass (fun M => Φ.ExactOn M) fun u => (β.map u).graph := fun _ p =>
  ⟨⟨_, β.exact 0 p.le, by simp⟩, fun _ => Class.sup _ (Class.submoduleClass_lat (isBounded_of_bounded (β.bounded _)).old) (by simp)⟩

variable {F : Points.Far W} [F.Principal] [Countable F.I] {σ : Φ.Copy F} {P : F.Polys} {Λ : Gauss.Letter P.frame} {J O : Type} [Countable J] [Countable O] {s t : J → Type}
  {o : O → Type} [∀ j, Finite (s j)] [∀ j, Finite (t j)] [∀ a, Finite (o a)]

theorem exists_valuations (names : ∀ a, σ.IsLimitRepresentation (Λ.name a)) (c : S.Countable) (c' : T.Countable) (d : Disjoint P.frame.sites S)
    {C C' ρ ρ' S₁ S₂} (β : Φ.Generator C ρ S₁) (ϖ : Φ.Generator C' ρ' S₂)
    (gen : ∀ u : Ratios, Generators (fun t => Φ.diag (Φ.old (flag (.N τ) Λ.long.toActs t))) Λ.long.sites S (β.map u) (ϖ.map u))
    {q} (int : q ∈ integralFunctions₂ F.Integral) (φ : Ratios → Shared Φ.Star S (adjoin P.low.toActs σ.emb.range q)) (v : ∀ u, (φ u).IsValued)
    (cyclic : ∀ u : Ratios, IsCyclic σ.emb.symm (ordinary Φ Λ.both).toActs (β.map u) (ϖ.map u) (φ u))
    {B : SubField F.K} (part : IsPart B) (le : B ≤ σ.emb.range) (bounded : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : F.K.Sub ι⦄, B X → Φ.bounded (σ.emb.symm X))
    {G : ∀ j, F.K.Res.Sub (s j ⊕ t j)} {Ps : J → _} (hG : ∀ j, Becomes φ v T (Ps j) (G j)) {X : ∀ a, L.Sub (o a)} {X' : ∀ a, F.K.Sub (o a)}
    (hX : ∀ a, Bdl (X a) ∧ On Sᶜ (X a) ∧ off S B (X' a) ∧ σ.emb.symm (X' a) = Φ.diag (Φ.old (X a))) :
    ∃ V : Valuations W (adjoin P.low.toActs B q).fibres G fun j => usedOver Q W (Ps j), ∀ x h, Eigen.OverPlace W G X (fun a => red (X' a)) x (V.point x h) := by
  choose D com ker using fun u => Λ.commuting names c d (gen u)
  replace com u := (com u).closure
  have k (κ : Type) [Finite κ] (k : ℤ) (ε) : off S (adjoin P.low.toActs σ.emb.range q) (kernelAt κ P.low.toActs (fun i => k * q i) ε) :=
    ⟨kernelAt_adjoin _ _ _ _ _, On.compl (on_kernelAt P.low (mul_mem (intCast_mem _ k) int) ε) (P.sites_frame ▸ d.symm)⟩
  have e (u) (κ : Type) [Finite κ] (k ε) := (Λ.symm_kernelAt_eq_diag_baseSubspace (κ := κ) names k ε).2 ▸ (cyclic u).kernel κ k ε
  refine exists_valuations_of_reached φ v c c' (isPart_adjoin P.low (P.sites_frame ▸ P.frame.finite) part int) (sInf_le_sInf fun _ => And.imp_left le.trans) com
    (fun u => ?_) ?_ hG fun a => have ⟨b, o, x, e⟩ := hX a; ⟨b, o, ⟨le_adjoin _ _ _ x.1, x.2⟩, fun u => ((cyclic u).of_mem ⟨le x.1, x.2⟩).trans e⟩
  · obtain ⟨N, n⟩ := exists_subField c ((φ u).closed_preimage ((SubField.closed _).inf (On.closed _)) (D u).closed_closure)
      fun ι _ g X f x => ⟨off_perm f x.1, show (D u).closure (φ u _) from ((φ u).map_perm f x.1).symm ▸ (com u).copy f x.2⟩
    have : adjoin P.low.toActs σ.emb.range q ≤ N := sInf_le ⟨le_of_off c fun ι _ X x => (n x.2).2 ⟨⟨le_adjoin _ _ _ x.1, x.2⟩,
      show (D u).closure (φ u _) from ((cyclic u).of_mem x).symm ▸ (com u).off (σ.emb.symm.on x.1 x.2)⟩,
      fun κ _ j ε => (n (k κ j ε).2).2 ⟨k κ j ε, show (D u).closure (φ u _) from (e u κ j ε).symm ▸ subset_closure (ker u κ j ε)⟩⟩
    exact fun ι _ X x => ((n x.2).1 (this x.1)).2
  obtain ⟨N, n⟩ := exists_reached φ c com
  suffices adjoin P.low.toActs B q ≤ N from fun ι _ X x => ((n x.2).1 (this x.1)).2
  refine sInf_le ⟨le_of_off c fun ι _ X x => (n x.2).2 ⟨⟨le_adjoin _ _ _ (le x.1), x.2⟩, ?_⟩, fun κ _ j ε => (n (k κ j ε).2).2 ⟨k κ j ε, fun θ p => ?_⟩⟩
  · simp only [(cyclic _).of_mem ⟨le x.1, x.2⟩]
    exact .const (isBounded_of_bounded (bounded x.1)) c (σ.emb.symm.on (le x.1) x.2) fun u => (com u).off
  obtain ⟨⟨R, r, a⟩, m⟩ := Λ.kernel_eq_generator_expression (κ := κ) isBallClosedClass_exactOn (fun b θ p => ⟨⟨_, (Exact.old fun _ => ⟨b, le_rfl⟩).sup (.ball p.le), fun _ => rfl⟩,
    fun _ => Class.sup _ (Class.submoduleClass_lat (Φ.lim_mem_closure_consts_of_plain fun _ => Φ.plain_baseSubspace _)) (by simp)⟩) d gen β.reductionsMemClass_graph_generator ϖ.reductionsMemClass_graph_generator j ε θ p
  simp only [e]; exact .of_exact r a (fun u => Class.sup _ (Class.submoduleClass_lat ((D u).le_closure (ker u κ j ε))) (by simp)) m

end RankTwoForms.Integers.HugePrime
