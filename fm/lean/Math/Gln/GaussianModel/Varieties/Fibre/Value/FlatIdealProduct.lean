import Gln.GaussianModel.Varieties.Fibre.Value.FrameIntersection
import Gln.GaussianModel.Varieties.Fibre.FrobeniusGraph.SubbundleReduction
import Gln.GaussianModel.Varieties.Contraction.TorsionTests
import Gln.GaussianModel.Varieties.Contraction.Kernel

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Topology Module RamanujanBound RamanujanBound.Variety Function Finset Contract Local Local.Value GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen kos)
open Fintype (card)
open scoped Kronecker CategoryTheory

variable {A Λ k : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring Λ] [BigLength Λ] {G : Local A} {S : Blocks} (L : Layout S G)
  {X : Variety A} [e : Embedded X S] [base : Jets.Base X] (Q : G.Value Λ) (J : G.I → Ideal X.A) [Field k] [Algebra A k] (Y : Variety k) [e' : Embedded Y S] {p : A}

local notation "ρ" => Embedded.change e e'

omit [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] base in
theorem exists_notMem {σ : Type} (s : X.System σ) (x : X.Point) : ∃ j, s.val j ∉ x.ideal :=
  not_forall.1 fun h => x.relevant (s.irr_le.trans (x.isPrime.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 h))))

theorem summand_deg (M : X.Mod) {g} [Module.Finite A (M.deg g)] [Free A (M.deg g)] {x : ℝ} (l : finrank A (M.deg g) ≤ x) : Summand (M.deg g) x :=
  ⟨‹_›, ‹_›, l, M.proj g, M.proj_mem g, fun _ => M.proj_of_mem⟩

variable (X) in
theorem bounded_forms (c) : Bounded L.frame.w (forms L X c) := (Jets.exists_basis X ⌈c⌉₊).imp fun C h i =>
  have ⟨_, b, l⟩ := h _ (L.pos i) _ fun k => Layout.ceil_le c (L.u i k)
  have : Free A (X.O.deg _) := .of_basis b
  summand_deg X.O (by rwa [L.card, finrank_eq_card_basis b])

theorem contract_mem (𝔤 : G.Frame) [G.Has 𝔤] {E : G.I → Submodule A X.A} {c} (le : ∀ i, E i ≤ forms L X c i) {y : ∀ i, 𝔤.w i → (L.frame.mul 𝔤).w i → X.A}
    (m : ∀ i a b, y i a b ∈ E i) (q) : (fun l => Q.op (G.mat (L.frame.mul 𝔤) fun i => .of fun a b => l i a.1 (y i a.2 b)) q) ∈ (action Q L.frame).span E := by
  obtain ⟨K, _, v, h⟩ := small_forms L X (adm_forms L X c)
  choose v eq using fun i => exists_span_eq (N := E i) fun _ m => h i (le i m)
  choose r z using fun i a b => (Submodule.mem_span_range_iff_exists_fun A).1 ((eq i).ge (m i a b))
  convert sum_mem fun j (_ : j ∈ univ) => (action Q L.frame).pure_mem (E := E) (v := fun i u => v i (j, u)) (fun i u => (eq i).le (Submodule.subset_span ⟨_, rfl⟩)) (Q.op (G.mat (L.frame.mul 𝔤) fun i => .of fun a b => r i a.2 b (j, a.1)) q)
  rename_i l
  simp only [Finset.sum_apply, Action.pure_apply, action, RingHom.comp_apply, ← G.mat_left L.frame 𝔤, ← End.mul_apply, ← map_mul]
  rw [← LinearMap.sum_apply, ← map_sum, ← map_sum]
  congr 3; ext i a b
  simp [← z, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm]

theorem mem_top {c s} (m : evals L X Q s ∈ (action Q L.frame).span (forms L X c)) : s ∈ L.top X Q ⊤ c := (evals_injective L X Q).mem_set_image.1 ((map_top L X Q c).ge m)

theorem evals_smul {H} (a : (e.bounds L.u).Adm H) {f : G.I → X.A} (m : ∀ i, f i ∈ H i) (s) :
    evals L X Q ((L.sec X Q).smul f s) = push Λ (fun i => Algebra.lsmul A A X.A (f i)) (evals L X Q s) :=
  funext fun l => Q.eval_smul ⟨H, a, m⟩ l s

theorem eval_act {H} (a : (e.bounds L.u).Adm H) {𝔤 : G.Frame} [G.Has 𝔤] {f : 𝔤.Mat fun _ => X.A} (en : Entries H f) (l v q) :
    Q.eval l ((L.sec X Q).act (𝔤.ker f) (Q.pure v q)) = Q.op (G.mat (L.frame.mul 𝔤) fun i => .of fun a b => l i a.1 (f i a.2 b.2 * v.1 i b.1)) q := by
  have := Q.toMod.eval_act (P := fun _ => X.A) (m := fun i => (f i).map (1 ⊗ₜ ·)) ((Bounds.right (.all fun _ => A) (e.bounds L.u)).adm a) (fun i a b => ⟨_, en i a b, rfl⟩) l v q
  rw [show 𝔤.ker (fun i => (f i).map ((1 : A) ⊗ₜ[A] ·)) = fun i x y => 1 ⊗ₜ 𝔤.ker f i x y by ext; simp [Contract.Frame.ker, TensorProduct.tmul_ite]] at this
  refine this.trans ?_
  change Q.op (G.mat (L.frame.mul 𝔤) _) q = _
  congr 3; ext; simp [Contract.coefs]

abbrev part (c : ℚ) (i) := forms L X c i ⊓ (J i).restrictScalars A

def times (c : ℚ) : Submodule Λ (Unit → L.sec X Q) := (Submodule.pi .univ fun _ => (action Q L.frame).span (part L J c)).comap ((evals L X Q).compLeft Unit)

theorem times_eq (c) : times L Q J c = ⨆ (v : ∀ i, L.frame.w i → X.A) (m : ∀ i u, v i u ∈ part L J c i), (LinearMap.pi fun _ : Unit => Q.pure (toVec (m · · |>.1))).range := by
  refine le_antisymm (fun s m => ?_) (iSup₂_le fun v m => ?_)
  · obtain ⟨t, m, z⟩ := (action Q L.frame).span_le (N := Submodule.map (evals L X Q ∘ₗ .proj (φ := fun _ => L.sec X Q) ())
      (⨆ (v : ∀ i, L.frame.w i → X.A) (m : ∀ i u, v i u ∈ part L J c i), (LinearMap.pi fun _ : Unit => Q.pure (toVec (m · · |>.1))).range))
      (fun v m q => ⟨_, Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem m ⟨q, rfl⟩), evals_pure L X Q _ q⟩) (m () trivial)
    exact (funext fun _ => evals_injective L X Q z : t = s) ▸ m
  · rintro _ ⟨q, rfl⟩ _ _
    change evals L X Q (Q.pure _ q) ∈ (action Q L.frame).span _
    rw [evals_pure]; exact Action.pure_mem _ m q

theorem mlen_times_eq_mlen_span (c) : moduleLength Λ (times L Q J c) = moduleLength Λ ((action Q L.frame).span (part L J c)) :=
  moduleLength_congr <| .ofBijective ((evals L X Q ∘ₗ .proj (φ := fun _ => L.sec X Q) ()).restrict (p := times L Q J c) (q := (action Q L.frame).span (part L J c)) fun _ m => m () trivial)
    ⟨fun _ _ z => Subtype.ext (funext fun _ => evals_injective L X Q congr(($z).1)), fun s =>
      have ⟨t, _, z⟩ := (map_top L X Q c).ge (Action.span_mono _ (fun _ => inf_le_left) s.2)
      ⟨⟨fun _ => t, fun _ _ => Set.mem_of_eq_of_mem z s.2⟩, Subtype.ext z⟩⟩

variable (one : moduleLength Λ Q = 1)

include one in
theorem graded_times {z : G.O} [Central z] (kill : Q.op z = 0) : L.Graded X z ((L.sec X Q).pi Unit) (times L Q J) where
  stable c x := show times L Q J c ≤ (times L Q J c).comap _ by
    rw [times_eq]
    exact iSup₂_le fun v m => Set.range_subset_iff.2 fun q => Submodule.mem_iSup_of_mem v (Submodule.mem_iSup_of_mem m ⟨_, funext fun _ => (op_pure ..).symm⟩)
  kill _ s _ := funext fun a => Tens.ext fun l => (eval_op z l (s a)).trans (by rw [Central.shift, kill]; rfl)
  fin c := ⟨mlen_times_eq_mlen_span L Q J c ▸ ((action Q L.frame).finLen L.card_pos one (bounded_forms L X c) fun _ => inf_le_left).1⟩
  maps c d 𝔤 _ f en := show times L Q J c ≤ (times L Q J d).comap _ from (times_eq L Q J c).trans_le <| iSup₂_le fun v m => Set.range_subset_iff.2 fun q _ _ => by
    refine Action.mem_of_apply (fun l => ?_) (contract_mem L Q 𝔤 (E := part L J d) (fun _ => inf_le_left) (y := fun i a b => f i a b.2 * v i b.1)
      (fun i a b => ⟨X.mul_mem (en ..) (m i b.1).1 (by rw [← map_add]; congr; ext; simp), (J i).mul_mem_left _ (m i b.1).2⟩) q)
    refine (eval_act L Q (L.adm_between X c d) en l (toVec (m · · |>.1)) q)

variable (X) in
def reduce : X.A →ₛₗ[algebraMap A k] Y.A := ⟨(ρ).ring.toAddMonoidHom, by simp [Algebra.smul_def, Map.Linear.commutes]⟩

variable (X) in
def reducePi (ι : Type) : (ι → X.A) →ₛₗ[algebraMap A k] ι → Y.A := ⟨⟨(reduce X Y ∘ ·), by simp [funext_iff]⟩, by simp [funext_iff]⟩

abbrev reduced (d : ℕ) (i : G.I) := Y.deg (d • e'.unit (L.u i)) ⊓ ((J i).map (ρ).ring).restrictScalars k

variable (p) in
structure Tight (d : ℕ) (x : ℝ) : Prop where
  ratio : (action Q L.frame).Ratio (finrank k <| reduced L J Y d ·) x
  near : ∀ y > x, ∃ (n : G.I → ℕ) (K : _), (action Q L.frame).Kills (p ^ n ·) ∧ (∃ z ≤ y, (action Q L.frame).Ratio (finrank k <| reduced (X := X) L K Y d ·) z) ∧
    ∀ᶠ i in G.filter, ∀ f ∈ forms L X d i, ∀ j < n i, p ^ j • f ∈ J i → reduce X Y f ∈ reduced L K Y d i

variable [∀ i, X.Homog (J i)] [RingHomSurjective (algebraMap A k)] (H : IsResidue k p) {L Q J Y} {d : ℕ} {x : ℝ}

instance instFiniteDimensionalSubtypeAMemSubmoduleDeg (g) : FiniteDimensional k (Y.deg g) := Y.O.finite_deg g

theorem map_pi {ι : Type} (W : ι → Submodule A X.A) : (Submodule.pi .univ W).map (reducePi X Y ι) = .pi .univ fun i => (W i).map (reduce X Y) :=
  SetLike.coe_injective (Set.piMap_image_univ_pi (fun _ => reduce X Y) _)

theorem finrank_pi {ι : Type} [Fintype ι] (W : ι → Submodule k Y.A) [∀ i, FiniteDimensional k (W i)] : finrank k (Submodule.pi .univ W) = ∑ i, finrank k (W i) :=
  (piEquiv W).finrank_eq.trans (finrank_pi_fintype k)

instance instFiniteDimensionalSubtypeForallAMemSubmodulePiUnivOfFintype {ι : Type} [Fintype ι] (W : ι → Submodule k Y.A) [∀ i, FiniteDimensional k (W i)] : FiniteDimensional k (Submodule.pi .univ W) := .equiv (piEquiv W).symm

theorem kills_frame {c : G.I → A} (h : (action Q L.frame).Kills c) (𝔣 : G.Frame) [G.Has 𝔣] : (action Q 𝔣).Kills c := by
  simp only [Action.Kills, Matrix.smul_one_eq_diagonal] at h ⊢
  exact (congrArg (Q.op <| G.act ·) (𝔣.ker_diagonal L.frame c)).trans h

include H

theorem map_part (d : ℕ) (i) : (part L J d i).map (reduce X Y) = reduced L J Y d i := by
  rw [part, forms_nat]
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f m => ⟨by simpa using! (ρ).map_mem m.1, Ideal.mem_map_of_mem _ m.2⟩) fun f m => ?_
  obtain ⟨g, h, z⟩ := (Ideal.mem_map_iff_of_surjective _ (H.reduces X e').surj).1 m.2
  obtain ⟨g, h, z⟩ := H.lift (M := X.O.sub (J i)) (N := Y.O) ((ρ).ring.toSemilinearMap.comp (J i).subtype) (fun _ _ => (ρ).map_mem) (g := d • e.unit (L.u i))
    (by simpa using m.1) ⟨⟨g, h⟩, z⟩
  exact ⟨g.1, ⟨h, g.2⟩, z⟩

include one

theorem Tight.rlen (T : Tight L Q J Y p d x) : rlen Λ (times L Q J d) = x := by
  rw [Jets.rlen, mlen_times_eq_mlen_span]
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y l => ?_) ?_
  · obtain ⟨n, K, kill, ⟨z, l, lim⟩, near⟩ := T.near y l
    exact ((action Q L.frame).rlen_span_le_of_ratio L.card_pos one (bounded_forms L X d) (fun _ => inf_le_left) H.zero (fun _ => reduce X Y) kill (fun _ _ => (H.reduces X e').zero.1) _ lim
      (near.mono fun i h f m j l z => h f m j l z.2)).trans l
  obtain ⟨n, -, kill, -⟩ := T.near _ (lt_add_one x)
  exact (action Q L.frame).le_rlen_span_of_ratio_map L.card_pos one (bounded_forms L X d) (fun _ => inf_le_left) H.zero (fun _ => reduce X Y) kill (T.ratio.congr fun i => by dsimp only; rw [map_part H])

theorem degreeDefect_times_nonpos {x : ℕ → ℝ} (T : ∀ c ≥ d, Tight L Q J Y p c (x c)) (good : ∀ᶠ i in G.filter, e'.GoodFrom (Y.O.sub ((J i).map (ρ).ring)) (d • e'.unit (L.u i))) :
    L.degreeDefect X ((L.sec X Q).pi Unit) (times L Q J ·) d ≤ 0 := by
  let σ := Finset (Fin (S.width + 1))
  let θ := action Q L.frame
  let N := Submodule.pi .univ fun t : σ => times L Q J (d + #t : ℕ)
  have (c : ℚ) : Fibre.FinLen Λ (times L Q J c) := have := θ.finLen L.card_pos one (bounded_forms L X c) (E := part L J c) fun _ => inf_le_left; .of_le (mlen_times_eq_mlen_span L Q J c).le
  suffices rlen Λ N / 2 ≤ rlen Λ (N.map (kos (L.axes X ((L.sec X Q).pi Unit)))) by
    rw [Layout.degreeDefect, koszulHomologyLength₄, show Contract.chains (fun n : ℤ => times L Q J n) (fun _ : Fin (S.width + 1) => 1) d = N from
      congrArg (Submodule.pi _) (funext fun _ => congrArg (times L Q J) (by simp))]; linarith
  let δ (i) : End A (σ → X.A) := (Koszul.d (e.axes (L.u i)).val).restrictScalars A
  let E (i) := (Submodule.pi .univ fun t : σ => part L J (d + #t : ℕ) i).map (δ i)
  have step {A : Type} [CommRing A] {X : Variety A} {y : X.System (Fin (S.width + 1))} {c : σ → X.A} (h : ∀ t, c t ∈ X.deg ((d + #t) • y.deg)) (t) :
      Koszul.d y.val c t ∈ X.deg ((d + #t) • y.deg) := sum_mem (t := t) fun j m => zsmul_mem (X.mul_mem (y.mem j) (h _) (by rw [← card_erase_add_one m]; module)) _
  obtain ⟨n, -, kill, -⟩ := (T d le_rfl).near _ (lt_add_one _)
  choose C B using fun t : σ => bounded_forms L X (d + #t : ℕ)
  refine (θ.le_rlen_span_of_ratio_map (E := E) L.card_pos one ⟨∑ t, C t, fun i => (Summand.pi (B · i)).mono (sum_mul ..).ge⟩ ?_ H.zero (fun _ => reducePi X Y σ) kill ?_).trans ?_
  · rintro i _ ⟨c, m, rfl⟩ t -
    exact (congr_fun (forms_nat L X _) i).ge (step (y := e.axes (L.u i)) (fun t => (congr_fun (forms_nat L X _) i).le (m t trivial).1) t)
  · rw [realLength_pi, sum_congr rfl fun t _ => (T _ le_self_add).rlen one H]
    refine ((tendsto_finsetSum _ fun (t : σ) _ => (T (d + #t) le_self_add).ratio).div_const 2).congr' (good.mono fun i good => ?_)
    let δ' : End k (σ → Y.A) := (Koszul.d (e'.axes (L.u i)).val).restrictScalars k
    let W := Submodule.pi .univ fun t : σ => reduced L J Y (d + #t) i
    have eq : (E i).map (reducePi X Y σ) = W.map δ' := by
      simp only [W, ← map_part H, ← map_pi, E, ← Submodule.map_comp]
      congr 1; refine LinearMap.ext fun c => funext fun t => ?_; change (ρ).ring (Koszul.d _ c t) = Koszul.d (e'.axes (L.u i)).val ((ρ).ring ∘ c) t; simp [Koszul.d_apply]
    have ex : W ⊓ δ'.ker = W.map δ' := by
      refine le_antisymm (fun c m => ?_) (Submodule.map_le_iff_le_comap.2 fun c m => ⟨fun t _ => ⟨step (y := e'.axes (L.u i)) (c := c) (m · trivial |>.1) t,
        sum_mem (t := t) fun j _ => zsmul_mem (Ideal.mul_mem_left _ _ (m _ trivial).2) _⟩, show Koszul.d (e'.axes (L.u i)).val (Koszul.d (e'.axes (L.u i)).val c) = 0 by simp⟩)
      have comp := Koszul.d_comp (e'.axes (L.u i)).val ((J i).map (ρ).ring).subtype
      obtain ⟨b, h, z⟩ := exists_koszul (e'.axes (L.u i)) (fun n => good.good _ (congrArg _ (e'.unit_times n _))) (c := fun t => ⟨c t, (m.1 t trivial).2⟩)
        (fun t => Y.O.mem_of_eq (m.1 t trivial).1 (add_smul ..)) (funext fun t => Subtype.ext congr($((comp fun t => ⟨c t, (m.1 t trivial).2⟩).symm.trans (LinearMap.mem_ker.1 m.2)) t))
      exact ⟨_, fun t _ => ⟨Y.O.mem_of_eq (h t) (add_smul ..).symm, (b t).2⟩, (comp b).trans (congrArg _ z)⟩
    have := (δ' ∘ₗ W.subtype).finrank_range_add_finrank_ker
    rw [LinearMap.range_comp, Submodule.range_subtype, ← Submodule.finrank_map_subtype_eq W, LinearMap.ker_comp, Submodule.map_comap_subtype, ex, finrank_pi, ← eq] at this
    dsimp only
    rw [← sum_div, ← Nat.cast_sum, ← this]; push_cast; ring
  let Ψ := (evals L X Q ∘ₗ .proj (φ := fun _ => L.sec X Q) ()).compLeft σ
  refine realLength_le <| .trans (moduleLength_le_of_injective ((LinearMap.pi fun t => push Λ fun _ => .proj t).restrict (p := θ.span E) (q := (N.map _).map Ψ) ?_) ?_) (moduleLength_map_le Ψ _)
  · refine θ.span_le (E := E) (N := ((N.map (kos (L.axes X ((L.sec X Q).pi Unit)))).map Ψ).comap
      (LinearMap.pi fun t => push Λ fun _ => .proj (φ := fun _ : σ => X.A) t)) fun v m q => ?_
    choose c m z using m
    obtain rfl := funext₂ z
    refine ⟨_, ⟨fun t _ => Q.pure (toVec (m · · t trivial |>.1)) q, fun t _ => (times_eq ..).ge
      (Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (m · · t trivial) ⟨q, rfl⟩)), rfl⟩, funext fun t => ?_⟩
    refine .trans ?_ (congrArg (θ.pure · q) (show ∑ j ∈ t, Koszul.sign j t • (fun i u => (e.axes (L.u i)).val j * c i u (t.erase j)) = _ by ext; change _ = Koszul.d _ _ t; simp [Koszul.d_apply]))
    simp only [Ψ, LinearMap.compLeft_apply, comp_apply, Jets.kos_apply, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_congr rfl fun j _ => congrArg _ ((evals_smul L Q (L.adm_whole X 1) (fun i => by simpa only [one_smul] using! (e.axes (L.u i)).mem j) _).trans (congrArg _ (evals_pure ..)))
  · refine (injective_iff_map_eq_zero _).2 fun s z => Subtype.ext <| .trans ?_ <| (θ.push_sum univ (fun t _ => .single A (fun _ => X.A) t ∘ₗ .proj t) s.2).trans <|
      sum_eq_zero fun t _ => congrArg (push Λ fun _ => .single A (fun _ => X.A) t) congr(($z).1 t)
    exact θ.push_congr (f := fun _ => .id) s.2 (by simp [univ_sum_single])

omit one H [∀ i, X.Homog (J i)] in
theorem sliced_iff (𝔣 : G.Frame) [G.Has 𝔣] {ι : G.I → Type} [∀ i, Fintype (ι i)] {n} (K : Coords (Fin n) 𝔣.w fun i => (⊤ : Submodule A (ι i → A))) {s : Unit → _}
    (m : s () ∈ (action Q (L.frame.mul 𝔣)).span fun i => .pi .univ fun _ : ι i => forms L X d i) :
    s ∈ sliced L X Q 𝔣 (.pi .univ fun _ => (action Q L.frame).span (part L J d)) ↔ s () ∈ (action Q (L.frame.mul 𝔣)).span fun i => .pi .univ fun _ : ι i => part L J d i := by
  classical
  obtain ⟨_, ⟨c⟩⟩ := exists_forms L X d
  refine (Submodule.mem_iInf _).trans ⟨fun h => ?_, fun h l _ _ => ?_⟩
  · rw [← (action Q (L.frame.mul 𝔣)).expand (c.mul K) m, Fintype.sum_prod_type_right]
    refine sum_mem fun j _ => ?_
    refine Action.induction (p := fun t => ∑ a, (action Q (L.frame.mul 𝔣)).pure ((c.mul K).vec (a, j)) (t (c.cov a)) ∈
      (action Q (L.frame.mul 𝔣)).span fun i => .pi .univ fun _ : ι i => part L J d i) (h (K.cov j) () trivial) (fun v m q => ?_)
      fun _ _ a b => by simpa only [Pi.add_apply, map_add, sum_add_distrib] using add_mem a b
    have (l : Cov (fun _ => X.A) L.frame) : (action Q L.frame).pure v q l = (action Q (L.frame.mul 𝔣)).op (fun i => pair l v i ⊗ₖ 1) q := congr(Q.op $((G.mat_left L.frame 𝔣 (pair l v)).symm) q)
    simp only [this, Action.pure_op]
    rw [← LinearMap.sum_apply, ← map_sum]
    refine (action Q (L.frame.mul 𝔣)).pure_mem (fun i u => ?_) q
    intro a _
    refine Set.mem_of_eq_of_mem (y := K.vec j i u.2 a • v i u.1) ?_ ((part L J d i).smul_mem _ (m i u.1))
    conv_rhs => rw [← c.sum i _ (m i u.1).1]
    simp [Coords.mul, Fintype.sum_prod_type, Matrix.one_apply, pair, smul_sum, smul_comm (K.vec j i u.2 a), ite_apply]
  · refine Action.span_le _ (N := ((action Q L.frame).span (part L J d)).comap (.funLeft Λ Q fun f i (u : (L.frame.mul 𝔣).w i) => l i u.2 ∘ₗ (f i u.1).compLeft _)) (fun v m q => ?_) h
    refine Action.mem_of_apply (fun f => ?_) (contract_mem L Q 𝔣 (E := part L J d) (fun _ => inf_le_left)
      (y := fun i a b => ∑ x, l i a (Pi.single x 1) • v i b x) (fun i a b => sum_mem fun x _ => Submodule.smul_mem _ _ (m i b x trivial)) q)
    refine congrArg (Q.op <| G.mat (L.frame.mul 𝔣) ·) (funext₃ fun i a b => (congrArg (l i a.2) (pi_eq_sum_univ' _)).trans ?_) |> (LinearMap.congr_fun · q)
    simp [mul_comm]

omit one in
variable (X Y) in
theorem exists_stage (K : Type) [OpField K] [Algebra k K] [Y.IsSmooth] : ∃ c, ∀ {u a b} {E : Ord X} {M} (J : Ideal X.A) [X.Homog J] {h}, Ripens Y u a 0 E M →
    e'.GoodFrom (Y.O.sub (J.map (ρ).ring)) h → b • e'.unit u - h - e'.unit c ∈ e'.cone → ∀ F : Submodule A _, E.deg u (b + a : ℕ) = F →
    letI W := Submodule.pi .univ fun _ => X.deg ((b + a) • e.unit u) ⊓ J.restrictScalars A; letI r := reducePi X Y (Word X u E.word)
    (F ⊓ W).map r = F.map r ⊓ W.map r ∧ finrank k ((F ⊓ W).map r) = ClassSpace.chi (ClassSpace.twist (b • e'.unit u) (ClassSpace.ord K ((ρ).pull M) * ClassSpace.ord K (Y.O.sub (J.map (ρ).ring)))) := by
  obtain ⟨c, meet⟩ := exists_meet (Y := Y) K
  refine ⟨c, fun {u a b E M} J _ h ⟨ν, model, flat, inj⟩ good big F eq => ?_⟩
  have R := H.reduces X e'
  have := model.nice.finite
  replace eq := eq.symm.trans (model.image b)
  have deg : (ρ).deg (b • e.unit u) = b • e'.unit u := by simp
  obtain ⟨sub, dim⟩ := meet _ _ ((ρ).pullMap ν) _ _ h (projDimLE_zero_iff.1 flat) (model.nice.good_pull Y H) good (e'.smul_mem_cone b u) big (inj rfl _)
  rw [← dim]; rw [← deg] at sub ⊢
  let ι : Type := Word X u E.word
  set W := Submodule.pi .univ fun _ : ι => X.deg ((b + a) • e.unit u) ⊓ J.restrictScalars A
  set r := reducePi X Y ι
  let N := ((ρ).pull M).sub (J.map (ρ).ring • ⊤)
  obtain ⟨μ, hμ⟩ : ∃ μ : (ρ).pull M →ₗ[k] ι → Y.A, ∀ m, μ ((ρ).toPull M m) = r (ν m) :=
    ⟨.pi fun i => ((ρ).descLin ((ρ).ring.toSemilinearMap.comp (ν ≫ Mod.piProj _ i).hom)).restrictScalars k, fun m => funext fun i => (ρ).descLin_toPull ..⟩
  let f : N.deg ((ρ).deg (b • e.unit u)) →ₗ[k] ι → Y.A := μ ∘ₗ (Submodule.subtype _).restrictScalars k ∘ₗ Submodule.subtype _
  have lift (n : N.deg ((ρ).deg (b • e.unit u))) : ∃ m ∈ M.deg (b • e.unit u), m ∈ J • (⊤ : Submodule X.A M) ∧ (ρ).toPull M m = n.1.1 := by
    suffices n.1.1 ∈ Set.range (((ρ).toPull M).comp (J • ⊤ : Submodule X.A M).subtype) from
      (H.lift (M := M.sub (J • ⊤)) (N := (ρ).pull M) (((ρ).toPull M).comp (J • ⊤ : Submodule X.A M).subtype)
        (fun _ m k => (ρ).toPull_mem (M := M) (m := m.1) k) (n := n.1.1) n.2 this).elim fun m h => ⟨_, h.1, m.2, h.2⟩
    refine Submodule.smul_induction_on n.1.2 (fun x m y _ => ?_) fun _ _ ⟨x, p⟩ ⟨y, q⟩ => ⟨x + y, by rw [map_add, p, q]⟩
    obtain ⟨⟨x, hx, rfl⟩, y, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ R.surj).1 m, (ρ).toPull_surjective R.surj M y
    exact ⟨⟨x • y, Submodule.smul_mem_smul hx trivial⟩, map_smulₛₗ ((ρ).toPull M) x y⟩
  have low : f.range ≤ (F ⊓ W).map r := Set.range_subset_iff.2 fun n => have ⟨m, h, j, z⟩ := lift n
    ⟨ν m, ⟨eq.ge ⟨m, h, rfl⟩, fun i _ => ⟨Models.mem h i, Submodule.smul_le (P := Submodule.comap (ν ≫ Mod.piProj _ i).hom J).2
      (fun x h m _ => by rw [Submodule.mem_comap, map_smul]; exact J.mul_mem_right _ h) j⟩⟩, (hμ m).symm.trans (congrArg μ z)⟩
  have high : F.map r ⊓ W.map r ≤ f.range := by
    classical
    rintro _ ⟨⟨_, hm, rfl⟩, w, hw, z⟩
    obtain ⟨m, h, rfl⟩ := eq.le hm
    refine ⟨⟨⟨_, sub _ ((ρ).toPull_mem h) ?_⟩, (ρ).toPull_mem h⟩, hμ m⟩
    change (ρ).toPull (ι → X.A) (ν m) ∈ _
    rw [pi_eq_sum_univ' (R := X.A) (ν m), map_sum]
    exact sum_mem fun i _ => map_smulₛₗ ((ρ).toPull (ι → X.A)) .. ▸ Submodule.smul_mem_smul (Set.mem_of_eq_of_mem congr($z.symm i) (Ideal.mem_map_of_mem (ρ).ring (hw i trivial).2)) trivial
  refine ⟨(Submodule.map_inf_le r).antisymm (high.trans low), ?_⟩
  rw [((Submodule.map_inf_le r).trans high).antisymm low, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun n z => ?_)]
  obtain ⟨m, h, -, q⟩ := lift n
  choose x hx using fun i => Mod.exists_preimage (p • CategoryTheory.CategoryStruct.id X.O) (Models.mem (ν := ν) h i) (R.zero.1 congr($(((hμ m).symm.trans (congrArg μ q)).trans z) i))
  have z : p • x = ν m := funext (hx · |>.2)
  obtain ⟨y, rfl⟩ := (model.iff b (hx · |>.1)).1 (model.sat b (hx · |>.1) H.ne (z ▸ (model.iff b (Models.mem h)).2 ⟨m, rfl⟩))
  exact Subtype.ext (Subtype.ext (q.symm.trans (R.toPull_eq_zero.2 ⟨y, model.inj ((ν.hom.map_smul_of_tower ..).trans z)⟩)))

end GaussianVarieties.Fibre
