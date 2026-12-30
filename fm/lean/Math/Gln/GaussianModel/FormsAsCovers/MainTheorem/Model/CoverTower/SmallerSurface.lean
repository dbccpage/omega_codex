import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.SurfaceMaps
import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.Main

noncomputable section
namespace FormsAsCovers.Cover.Hartogs
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Grand Grand.Volume Grand.Place Grand.Toric FarHeightComposite FormsAsCovers.Graph FormsAsCovers.Graph.JointVariety FormsAsCovers.Period.Over
open Grand.Limit (IsConvex)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [Subsingleton (NumberField.InfinitePlace (Fld n))] {𝓖 : Setting L n} {𝓗 : Setting L (base n)}
  {𝓒 : Powers.Factor} {f : (ℕ →₀ ℝ) →+ 𝓒.E} (J : Total 𝓖 𝓗 𝓒 f) {t : Set (ℕ →₀ ℝ)}

theorem ofMap_comp {Ω Ω' Ω'' : Lin} [Tensor Ω] [Complete Ω] [Laurent.Products Ω] [Tensor Ω'] [Complete Ω'] [Laurent.Products Ω'] [Tensor Ω''] [Complete Ω'']
    [Laurent.Products Ω''] (σ : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding Ω' Ω'') (a : Auto Ω) :
    Laurent.OpHom.ofFEmb (τ.comp σ) (ofMap a.1) = Laurent.OpHom.ofFEmb τ (ofMap (Auto.hom σ.toHom a).1) := by
  rw [← Laurent.Op.graph_inj]; simp only [Laurent.graph_ofFEmb, Volume.graph_ofMap]; exact congrArg (τ ·) (Auto.graph_hom σ.toHom a).symm

theorem holds_smaller {𝓓 : Powers.Factor} {γ : SitedFieldEmbedding 𝓓.F 𝓒.F} (const : ∀ A : 𝓒.F.Sub (Unit ⊕ Unit), 𝓒.k A ↔ ∃ B, 𝓓.k B ∧ γ B = A)
    (heights : ∀ h ∈ 𝓒.H, ∃ k ∈ 𝓓.H, ∀ (A : 𝓓.F.Sub (Unit ⊕ Unit)) T, tiltHt T (h.emb (γ A)) = tiltHt T (k.emb A)) :
    Holds J.monos J.Q 𝓓.H (.ofFEmb (J.third.comp γ)) := by
  have e a : Laurent.OpHom.ofFEmb (J.third.comp γ) a = Laurent.OpHom.ofFEmb J.third (Laurent.OpHom.ofFEmb γ a) := by
    rw [← Laurent.Op.graph_inj]; simp only [Laurent.graph_ofFEmb]; rfl
  refine ⟨Eq.trans (b := Laurent.OpHom.ofFEmb J.third '' {a | 𝓒.k a.graph}) (subset_antisymm (Set.image_subset_iff.2 fun a m =>
      ⟨_, (const _).2 ⟨_, m, (Laurent.graph_ofFEmb γ a).symm⟩, (e a).symm⟩)
    (Set.image_subset_iff.2 fun a m => ?_)) J.holds_third.const, fun ε p => ?_⟩
  · obtain ⟨B, k, q⟩ := (const _).1 m
    obtain ⟨b, rfl⟩ := (Laurent.range_graph_iff γ).1 ⟨_, trivial, q⟩
    exact ⟨b, show 𝓓.k b.graph from γ.isometry.injective (q.trans (Laurent.graph_ofFEmb ..)) ▸ k, e b⟩
  obtain ⟨δ, q, frac⟩ := J.holds_third.frac ε p
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt q 𝓒.H.card
  simp only [e]
  refine ⟨η, z, fun a g l => frac a _ (l.mono fun i l => (Finset.sum_le_card_nsmul _ _ (2 ^ a * η) fun h m => ?_).trans (by rw [nsmul_eq_mul, mul_left_comm]; gcongr))⟩
  obtain ⟨k, m, e⟩ := heights h m
  rw [Laurent.graph_ofFEmb, e]
  exact (Finset.single_le_sum (f := fun h : Height _ ⊤ => tiltHt (2 ^ a) (h.emb (g i).graph)) (fun _ _ => tiltHt_nonneg (by positivity) _) m).trans l

theorem livesOn_of_smaller {𝓓 : Powers.Factor} {γ : SitedFieldEmbedding 𝓓.F 𝓒.F} {g} {e : (ℕ →₀ ℝ) → 𝓓.E} {k : (ℕ →₀ ℝ) → ℕ →₀ ℝ} (maps : 𝓓.Maps 𝓒 γ g) (same : ∀ χ, g (e χ) = f (k χ))
    (hold : Holds J.monos J.Q 𝓓.H (.ofFEmb (J.third.comp γ))) {T : Set (Val (Wide n))} (ct : t.Countable)
    (holds : ∀ S : ModeratePlaces (listed 𝓓.H) (hyperfilter ℕ), ∀ᵐ x ∂S.μ, ∀ G : Val (Wide n), (∀ χ ∈ t, G (0, k χ) = S.order (𝓓.u (e χ)) x) → G ∈ T) :
    LivesOn J.numbers T := by
  obtain ⟨R⟩ := J.nonempty_room
  have x (φ : Wide n) := 𝓖.isUnits.agrees_rep (-φ.1.1)
  have y (φ : Wide n) := 𝓗.isUnits.agrees_rep (-φ.1.2)
  have z (φ : Wide n) := 𝓒.isUnits.agrees_rep (f (-φ.2))
  have mul {a b x y} (e : Laurent.UltraPower.mk (hyperfilter ℕ) a = R.j.hom x) (e' : Laurent.UltraPower.mk _ b = R.j.hom y) :
      Laurent.UltraPower.mk _ (a * b) = R.j.hom (x * y) := by rw [map_mul, map_mul, e, e']
  have eq (φ) := mul (mul ((J.holds_left.exists_orders R _).1 (x φ)) ((J.holds_right.exists_orders R _).1 (y φ))) ((J.holds_third.exists_orders R _).1 (z φ))
  have mono (φ) := J.monos.mul (J.monos.mul (J.mono_left (x φ)) (J.mono_right (y φ))) (J.mono_third (z φ))
  refine livesOn_of_ambient Joined.two_mul_frank R.polytope R.nonneg R.big R.dense (fun φ => ?_)
    (fun φ => R.sec (isPolytope_lin φ) (eq φ) (.of_mono (mono φ) (by simp))) fun μ _ mod s count => ?_
  · obtain ⟨b, -, i, -⟩ := J.monos.inv (mono φ)
    exact (QuaternionForms.SubAux.isUnit_map R.j.hom).1 (eq φ ▸ .of_mul_eq_one _ (map_mul_eq_one _ i))
  replace mod : R.Moderate 1 μ := by simpa [Room.Moderate, IsModerate] using mod
  obtain ⟨-, _, -, h⟩ := J.holds_third.exists_orders R 𝓒.isUnits
  obtain ⟨-, _, _, -, pure⟩ := h 1 one_pos μ mod
  obtain ⟨-, _, -, h⟩ := hold.exists_orders R 𝓓.isUnits
  obtain ⟨-, S, _, lim, small⟩ := h 1 one_pos μ mod
  filter_upwards [J.ae_pair R mod (count.image (-·.1)), J.ae_third R mod ((count.image fun φ => f (-φ.2)).union (ct.image (f <| k ·))), (ae_ball_iff count).2 fun φ _ =>
    (mod.ae_finite (R.lim (ops J.left fun i => (𝓖.u (-φ.1.1) i).rep))).and <| (mod.ae_finite (R.lim (ops J.right fun i => (𝓗.u (-φ.1.2) i).rep))).and <|
      mod.ae_finite (R.lim (ops J.third fun i => (𝓒.u (f (-φ.2)) i).rep)), lim.eventually (holds S), 
    (ae_ball_iff ct).2 fun χ _ => (pure (𝓒.isUnits.agrees_rep (f (k χ)))).and ((pure (same χ ▸ maps.agrees (𝓓.isUnits.agrees_rep (e χ)))).and (small (𝓓.isUnits.agrees_rep (e χ))))]
    with p ⟨c, v⟩ ⟨G, w⟩ fin holds pure
  refine ⟨c.val.coprod (G.comp f), holds _ fun χ m => by
    have l := (pure χ m).2.2.mean_pure
    simp only [ofMap_comp] at l
    simpa using ((w _ (.inr ⟨χ, m, rfl⟩)).mean_pure.symm.trans (pure χ m).1.mean_pure).trans ((pure χ m).2.1.mean_pure.symm.trans l), fun φ m => ?_⟩
  obtain ⟨i, j, k⟩ := fin φ m
  rw [(special p).map_mul (mul_mem i j) k, (special p).map_mul i j, ← map_neg]
  exact ((v _ ⟨φ, m, rfl⟩).1.mul (v _ ⟨φ, m, rfl⟩).2).mul (w _ (.inl ⟨φ, m, rfl⟩))

variable {J} in
theorem almost_of_livesOn {P : Type} [Meets (2 * frank n - 1) P] {x : P → _} {T} (r : Period.Over.Realises x J.numbers T) {ι : Type} [Countable ι] [Nonempty ι]
    {Δ : ι → Val (Wide n) → ℝ} (toric : ∀ i, IsToric (Δ i)) (lives : LivesOn J.numbers {G | ∀ ε > 0, ∃ i, Δ i G ≤ ε}) :
    ∀ᶠ p in almost P, ∀ ε > 0, ∃ i, Δ i (val (x p)) ≤ ε := by
  obtain ⟨e, onto⟩ := exists_surjective_nat ι
  let D : ℕ → Val (Wide n) → ℝ := Nat.rec (Δ (e 0) ⊔ 0) fun k D => D ⊓ (Δ (e k) ⊔ 0)
  have good (k) : IsToric (D k) ∧ 0 ≤ D k := k.rec ⟨(toric _).sup .zero, le_sup_right⟩ fun _ h => ⟨h.1.inf ((toric _).sup .zero), le_inf h.2 le_sup_right⟩
  have anti : Antitone D := antitone_nat_of_succ_le fun _ => inf_le_left
  have bdd (G) : BddBelow (Set.range (D · G)) := ⟨0, Set.forall_mem_range.2 fun k => (good k).2 G⟩
  suffices ∀ᶠ p in almost P, ⨅ k, D k (val (x p)) ≤ 0 from this.mono fun p l ε pos => by
    by_contra! no
    exact pos.not_ge (le_trans (le_ciInf fun k => k.rec (le_max_of_le_left (no _).le) fun _ h => le_min h (le_max_of_le_left (no _).le)) l)
  refine almost_nonpos fun H poly ε pos => ?_
  have shape (i) : ∃ Δ, IsPolytope Δ ∧ H i = fun p => Δ (val (x p)) := by
    obtain ⟨s, n, u, e⟩ := poly i
    choose! ψ k using fun v m => (r.mem_units v).1 (u v m)
    exact ⟨_, .fun_finsetSup' n fun v _ => isPolytope_unit (ψ v), funext fun p => (e p).trans (Finset.sup'_congr n rfl fun v m => (congrFun (k v m) p).symm)⟩
  choose Q q eq using shape
  obtain ⟨k, small⟩ := ((lives (good · |>.1) (good · |>.2) anti (fun G h => tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le ((good k).2 G),
    fun δ p => let ⟨k, l⟩ := onto.exists.1 (h _ (half_pos p)); (eventually_ge_atTop (k + 1)).mono fun _ le =>
      ((anti le).trans inf_le_right G).trans_lt (max_lt (by linarith) p)⟩) (prod_mem (t := .univ) fun i _ => of_mem_nef (q i))).eventually_le_const pos).exists
  refine ⟨fun p => D k (val (x p)), ?_, fun _ => (good k).2 _, fun _ => ciInf_le (bdd _) k, le_trans (le_of_eq ?_) small⟩
  · have convex {Δ} : IsPolytope Δ → IsConvex fun p => Δ (val (x p)) :=
      fun ⟨_, h, e⟩ => e ▸ .sup' h (f := fun φ p => val (x p) φ) fun φ _ => .of_unit ((r.mem_units _).2 ⟨φ, rfl⟩)
    obtain ⟨_, _, a, b, e⟩ := (good k).1
    exact e ▸ (convex a).isDivisor.sub (convex b).isDivisor
  · simpa [Fin.prod_univ_succ, eq] using r.computes (D := Fin.cons (D k) Q) (Fin.cases (good k).1 fun i => (q i).toric)

variable (𝓗) in
structure Follows (S : Summit.Total.Surface L n) {P : Type} (l : Filter P) (x : P → Pair n × (ℕ → ℝ)) : Prop where
  moderate {t : Set (ℕ →₀ ℝ)} {ι : Type} [Countable ι] [Nonempty ι] {Δ : ι → Val (Wide n) → ℝ} : (∀ i, IsToric (Δ i)) → t.Countable →
    (∀ M : ModeratePlaces (listed S.factor.H) (hyperfilter ℕ), ∀ᵐ y ∂M.μ, ∀ G : Val (Wide n), (∀ χ ∈ t, G (0, χ) = M.order (S.factor.u (0, χ)) y) →
      ∀ ε > 0, ∃ i, Δ i G ≤ ε) → ∀ᶠ p in l, ∀ ε > 0, ∃ i, Δ i (val (x p)) ≤ ε
  shares {φ χ} : Link.Shares 𝓗 φ (S.unit χ) → ∀ᶠ p in l, extra (x p).2 χ = (x p).1.det.val φ

variable (𝓗) in
theorem exists_universal (S : Summit.Total.Surface L n) : ∃ l, CountableInterFilter l ∧ Follows 𝓗 S l id ∧
    ∀ {P : Type} {k : Filter P} [CountableInterFilter k] {x}, Follows 𝓗 S k x → Tendsto x k l :=
  ⟨sSup {l | CountableInterFilter l ∧ Follows 𝓗 S l id}, ⟨fun _ c h => mem_sSup.2 fun l m => m.1.1 _ c fun s i => mem_sSup.1 (h s i) l m⟩,
    ⟨fun a b c => eventually_sSup.2 fun _ m => m.2.moderate a b c, fun h => eventually_sSup.2 fun _ m => m.2.shares h⟩,
    fun h => le_sSup ⟨inferInstance, fun a b c => h.moderate a b c, fun s => h.shares s⟩⟩

variable {S₀ S : Summit.Total.Surface L n} (T : Summit.Total.Core 𝓖 𝓗 S) {P : Type} [Meets (2 * frank n - 1) P] {x : P → Pair n × (ℕ → ℝ)} {A : Set (Pair n × (ℕ → ℝ))}
  (r : Period.Over.Realises x T.variety.numbers A)
include r

theorem follows_self : Follows 𝓗 S (almost P) x := ⟨almost_of_moderate r, fun h => h.ae_eq T.variety T.adelic.legs r⟩

open Summit.Total ClassField in
theorem follows_smaller (f : S₀.Hom S) : Follows 𝓗 S₀ (almost P) (f.place <| x ·) where
  moderate {t ι _ _ Δ} toric ct holds := by
    simp only [f.val_place]
    exact almost_of_livesOn r (fun i => (toric i).comp f.wide) (livesOn_of_smaller T.variety (𝓓 := S₀.factor) (e := (0, ·)) (k := Finsupp.mapDomain f.index) f.maps (fun _ => rfl)
      (holds_smaller T.variety (𝓓 := S₀.factor) (γ := sqMap f.le) (fun _ => ⟨fun ⟨C, _, e⟩ => ⟨_, ⟨C, trivial, rfl⟩, (sqMap_const f.le C).trans e⟩,
        by rintro ⟨_, ⟨C, -, rfl⟩, rfl⟩; exact ⟨C, trivial, (sqMap_const f.le C).symm⟩⟩) fun h m => (exists_height f.le h m).imp fun _ k => ⟨k.1, k.2.2.2⟩)
      ct fun M => (holds M).mono fun _ h G e => h (G.comp f.wide) e)
  shares {φ χ} := fun ⟨a, b, s, t, e⟩ => (Link.Shares.ae_eq (u := S.unit) (χ := χ.mapDomain f.index) ⟨a, fun i => Auto.hom (sqMap f.le).toHom (b i), s,
    fun h m => .trans (by simpa only [InvertibleMatrixClass.emb_matrixClass] using agree_sqMap f.le t m) (f.agrees χ h m),
    fun _ _ σ τ tie i => (e (σ := σ) (τ := τ.comp (sqMap f.le)) (fun _ _ X m => by simpa using tie (SubField.inclusion f.le X) (by simpa using m)) i).trans
      (congrArg (τ ·) (Auto.graph_hom (sqMap f.le).toHom (b i)).symm)⟩
      T.variety T.adelic.legs r).mono
      fun _ => (f.extra_comp ..).trans

end FormsAsCovers.Cover.Hartogs
