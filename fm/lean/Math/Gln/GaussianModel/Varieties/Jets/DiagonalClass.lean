import Gln.GaussianModel.Varieties.Jets.Main
import Gln.GaussianModel.Varieties.Jets.Filtration
import Gln.GaussianModel.Cohomology.Motive.Main
import Gln.GaussianModel.Ramanujan.Cycles.BundleProducts

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety GaussianCohomology GaussianFoundations.Laurent Finset ClassSpace
open Fintype (card)

section
variable {X Y : Variety Qbar} {σ τ : Type} {x : X.System σ} {c c' : ℕ} {N N' : ℝ} {E F H : X.Mod}

theorem IsBundle.pull_of (h : IsBundle x c N E) (f : Map Y X) {y : Y.System τ} (dvd : ∀ j, ∃ i, ∃ s ∈ Y.deg (y.deg - f.deg x.deg), y.val j = s * f.ring (x.val i)) :
    IsBundle y c N (f.pull E) := isBundle_of fun j => by
  obtain ⟨i, s, hs, q⟩ := dvd j
  obtain ⟨ι, v, φ, le, mem, -, sum⟩ := h i
  refine ⟨ι, fun r => s ^ c • f.toPull E (v r), fun r => s ^ c • f.descLin (f.ring.toSemilinearMap.comp (φ r)), le,
    fun r => (f.pull E).smul_mem' (Y.pow_mem hs c) (f.toPull_mem (mem r)) (by rw [map_nsmul]; module),
    Map.Pull.induction _ (fun m => ?_) (fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b, smul_add])
      fun b _ a => by rw [smul_comm _ b, ← a, smul_sum]; simp only [LinearMap.map_smul, smul_assoc]⟩
  rw [q, mul_pow, mul_smul, ← map_pow, ← LinearMap.map_smulₛₗ, ← sum, map_sum, smul_sum]
  exact sum_congr rfl fun r _ => by rw [LinearMap.smul_apply, Map.descLin_toPull]; simp; module

variable [X.Projective] {R : Type} [OpField R] [Algebra Qbar R]

theorem ord_short {i : E ⟶ F} {π : F ⟶ H} (s : X.ShortExact i.hom π.hom) (c : X.Coherent F) : ClassSpace.ord R F = .ord R E + .ord R H :=
  (isAdditive_ord R).of_exactOn_supp ⟨s.coherent₁ c, le_top⟩ ⟨c, le_top⟩ ⟨s.coherent₃ c, le_top⟩ i π (s.injOn _) (s.exactOn _) (s.surjOn _)

theorem ord_pi {ι : Type} [Fintype ι] (B : ι → X.Mod) [∀ p, Module.Finite X.A (B p)] : ClassSpace.ord R (.pi B) = ∑ p, .ord R (B p) :=
  Fintype.induction_empty_option (P := fun ι _ => ∀ (B : ι → X.Mod) [∀ p, Module.Finite X.A (B p)], ClassSpace.ord R (.pi B) = ∑ p, .ord R (B p))
    (fun _ _ _ σ h B _ => let _ := Fintype.ofEquiv _ σ.symm
      (ord_of_isoOn (Mod.piLift fun p => Mod.piProj B (σ p)) (.of_bijective (Equiv.piCongrLeft (B ·) σ).symm.bijective)).trans ((h _).trans (σ.sum_comp fun p => ClassSpace.ord R (B p))))
    (fun B _ => (isAdditive_ord R).null fun m => Subsingleton.elim (α := ∀ p, B p) 0 m ▸ zero_mem _)
    (fun _ _ h B _ => by
      rw [Fintype.sum_option, ← h, ord_of_isoOn (Mod.pair (Mod.piProj B none) (Mod.piLift fun p => Mod.piProj B (some p))) (.of_bijective (Equiv.piOptionEquivProd (β := (B ·))).bijective)]
      exact ord_short (i := Mod.inl _ _) (π := Mod.snd _ _) (.of_exact LinearMap.inl_injective .inl_snd LinearMap.snd_surjective) .of_finite) ι B

variable (x) in
def IsDiff (c : ℕ) (N : ℝ) (y : ClassSpace X R) : Prop := ∃ B B' : X.Mod, (∀ E ∈ [B, B'], Module.Finite X.A E ∧ IsBundle x c N E) ∧ y = .ord R B - .ord R B'

variable {y y' : ClassSpace X R}

theorem IsDiff.mono (h : IsDiff x c N y) (l : c ≤ c') (k : N ≤ N') : IsDiff x c' N' y :=
  have ⟨B, B', h, q⟩ := h; ⟨B, B', fun E m => (h E m).imp_right (·.mono l k), q⟩

theorem IsBundle.isDiff [Module.Finite X.A E] (h : IsBundle x c N E) (pos : 0 ≤ N) : IsDiff x c N (ClassSpace.ord R E) :=
  ⟨E, .pi fun _ : Empty => E, by simpa using ⟨⟨‹_›, h⟩, inferInstance, (IsBundle.pi fun _ : Empty => h).mono le_rfl (by simpa)⟩,
    by rw [(isAdditive_ord R).null (V := .pi _) fun m => Subsingleton.elim (α := Empty → E) 0 m ▸ zero_mem _, sub_zero]⟩

theorem IsDiff.neg (h : IsDiff x c N y) : IsDiff x c N (-y) := have ⟨B, B', h, q⟩ := h; ⟨B', B, fun E m => h E (by grind), by simp [q]⟩

theorem IsDiff.add (h : IsDiff x c N y) (h' : IsDiff x c N' y') : IsDiff x c (N + N') (y + y') := by
  have sum {E F : X.Mod} (a : Module.Finite X.A E ∧ IsBundle x c N E) (b : Module.Finite X.A F ∧ IsBundle x c N' F) :
      ∃ H : X.Mod, (Module.Finite X.A H ∧ IsBundle x c (N + N') H) ∧ ClassSpace.ord R H = .ord R E + .ord R F := by
    let B (p : Bool) : X.Mod := cond p E F
    have : ∀ p, Module.Finite X.A (B p) := Bool.rec b.1 a.1
    exact ⟨.pi B, ⟨inferInstance, by simpa using IsBundle.pi (B := B) (N := (cond · N N')) (Bool.rec b.2 a.2)⟩, (ord_pi B).trans (Fintype.sum_bool _)⟩
  obtain ⟨A, A', h, rfl⟩ := h
  obtain ⟨B, B', h', rfl⟩ := h'
  obtain ⟨C, a, p⟩ := sum (h A (by simp)) (h' B (by simp))
  obtain ⟨C', b, q⟩ := sum (h A' (by simp)) (h' B' (by simp))
  exact ⟨C, C', by simpa using ⟨a, b⟩, by rw [p, q]; abel⟩

theorem IsDiff.mul [X.IsSmooth] [Module.Finite X.A E] (h : IsDiff x c N y) (b : IsBundle x c' N' E) : IsDiff x (c + c') (N * N') (y * .ord R E) := by
  obtain ⟨A, A', h, rfl⟩ := h
  obtain ⟨⟨_, a⟩, _, a'⟩ := (List.forall_iff_forall_mem.2 h : _ ∧ _)
  exact ⟨A.tensor E, A'.tensor E, List.forall_iff_forall_mem.1 ⟨⟨inferInstance, a.tensor b⟩, inferInstance, a'.tensor b⟩,
    by rw [sub_mul, ord_mul_bundle .of_finite ⟨‹_›, b.flatOn⟩, ord_mul_bundle .of_finite ⟨‹_›, b.flatOn⟩]⟩

end

variable (X : Variety Qbar) {S : Blocks} [e : Embedded X S] (R : Type) [OpField R] [Algebra Qbar R]

local notation "e₂" => Embedded.prod (e := e) (e' := e)

abbrev layers (t : S.ι → ℕ) : X.Mod := .pi fun s : below t => e.layer s

theorem bundleOfRank_layers (z : Size S) : X.BundleOfRank (layers X z.t) z.rank := by
  rw [← z.sum_orders, ← sum_coe_sort]; exact .pi fun _ => bundleOfRank_layer X _

theorem exists_layers : ∃ c C, ∀ z : Size S, IsBundle (e.axes z.u) c (C * z.rank) (layers X z.t) := by
  obtain ⟨c, C, h⟩ := exists_layer X
  refine ⟨c, C, fun z => (IsBundle.pi fun s : below z.t => h z.u s fun i => (mem_range.1 (Fintype.mem_piFinset.1 s.2 i)).trans_le (z.le i)).mono le_rfl ?_⟩
  rw [← z.sum_orders, ← sum_coe_sort (below z.t), ← mul_sum]; simp [card_orders]

variable {X} in
theorem ord_thicken {Y : Variety Qbar} [Y.Projective] [Y.IsSmooth] (p : Map Y X) [p.Linear] (E : Y.Mod) [Module.Finite Y.A E] (t) :
    ClassSpace.ord R ((thicken p (e.thick t)).obj E) = push (graph p) (.ord R E * pull p (.ord R (layers X t))) := by
  have le : (X.prod Y).irr.map (graph p).ring ≤ Y.irr.radical := (Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_right)).trans <|
    Ideal.map_le_of_le_comap (Ideal.map_le_of_le_comap fun a m => Ideal.le_radical (Set.mem_of_eq_of_mem (pair_snd p (.id Y) a) m))
  rw [layers, ord_pi, sum_coe_sort _ fun s => ClassSpace.ord R (e.layer s), map_sum, mul_sum, map_sum]
  refine Adds.thicken (P := fun F y => (X.prod Y).Coherent F → ClassSpace.ord R F = y) p E ⟨fun _ n _ => (isAdditive_ord R).null n, fun F G f y i => ?_,
    fun _ _ _ _ _ _ _ _ s a b c => by rw [ord_short s c, a (s.coherent₁ c), b (s.coherent₃ c)]⟩ (fun s _ => ?_) t .of_finite
  · rw [ord_of_isoOn f i]
    exact imp_congr_left ⟨Mod.coherent_of_surjOn f i.surj, Mod.coherent_of_injOn f i.inj⟩
  · have b := (bundleOfRank_layer X s).1
    rw [pull_ord_of_acyclic p .of_finite (RightExact.acyclic_of_flatOn b.2 (Set.mapsTo_univ _ _)), ord_mul_bundle .of_finite (b.pull p), push_ord_of_le _ le .of_finite]

theorem ord_thick (t) : ClassSpace.ord R ((X.prod X).O.quot (e.thick t)) = CorrespondenceSpace.mult (.ord R (layers X t)) := by
  have := ord_thicken R (.id X) X.O t
  rw [ord_O, one_mul, pull_id] at this
  rw [CorrespondenceSpace.mult_def, ← this]
  have congr (I J : Ideal (X.prod X).A) [(X.prod X).Homog I] [(X.prod X).Homog J] (q : I = J) : ClassSpace.ord R ((X.prod X).O.quot I) = .ord R ((X.prod X).O.quot J) := by subst q; rfl
  let i := (X.snd X).pullStructureSheafIso
  refine (congr _ ((e.thick t).map (cross (.id X)).ring * ⊤) (by rw [cross_id, Ideal.map_id, Ideal.mul_top])).trans <|
    ord_of_isoOn (Mod.modIdealMap i.inv _) <| .of_bijective <| Function.bijective_iff_has_inverse.2 ⟨Mod.modIdealMap i.hom _, ?_, ?_⟩
  exacts [(Submodule.mkQ_surjective _).forall.2 fun m => congrArg (Submodule.mkQ _) (Mod.hom_inv_apply i m),
    (Submodule.mkQ_surjective _).forall.2 fun m => congrArg (Submodule.mkQ _) (Mod.inv_hom_apply i m)]

theorem exists_class_thick : ∃ (c : ℕ) (C : ℝ), ∀ z : Size S, ∃ V : X.Mod, X.BundleOfRank V z.rank ∧ IsBundle (e.axes z.u) c (C * z.rank) V ∧
    ClassSpace.ord R ((X.prod X).O.quot (e.thick z.t)) = CorrespondenceSpace.mult (ClassSpace.ord R V) :=
  have ⟨c, C, h⟩ := exists_layers X; ⟨c, C, fun z => ⟨_, bundleOfRank_layers X z, h z, ord_thick X R _⟩⟩

variable {X} in
theorem push_ord_good {Y : Variety Qbar} {T} [e' : Embedded Y T] (f : Map Y X) [f.Linear] (pos : ∀ g ∈ e.cone, f.deg g ∈ e'.cone) (N : Y.Mod) [Module.Finite Y.A N]
    (r : e'.GoodFrom N 0) : push f (.ord R N) = .ord R (f.push N) := by
  have good {g} (c : g - 0 ∈ e.cone) : N.Good (f.deg g) := r.at (by simpa using pos _ c)
  rw [push_ord f .of_finite, Variety.altSum, finsum_eq_single _ 0, pow_zero, one_smul]
  · refine (ord_of_isoOn (f.pushMap N.toH) (.mk (Mod.injOn_of_deg _ fun y _ g m h z => ?_) (e.surjOn_of_cone _ fun g c m h =>
      f.exists_pushMap _ h (((good c).exists (f.fromPush_mem h)).imp fun _ => And.right)))).symm
    obtain ⟨s, n, c⟩ := e.exists_cone y g 0
    replace h := Mod.smul_mem _ s.mem h
    exact ⟨_, n, f.push_eq h (zero_mem _) (((good c).eq_zero (f.fromPush_mem h) (toH_eq_zero.1 ((f.fromPush_pushMap N.toH _).symm.trans
      (by rw [LinearMap.map_smul, z, smul_zero, map_zero])))).trans (map_zero _).symm)⟩
  · rintro (_ | i) n; exact (n rfl).elim
    refine smul_eq_zero_of_right _ ((isAdditive_ord R).null (Mod.apply_mem_torsion (CategoryTheory.CategoryStruct.id _) fun y =>
      Mod.induction (P := (· ∈ y.killed _)) _ (fun g m h => ?_) fun _ _ => add_mem))
    obtain ⟨s, n, c⟩ := e.exists_cone y g 0
    replace h := Mod.smul_mem _ s.mem h
    exact ⟨_, n, f.push_eq h (zero_mem _) (.trans (((good c).higher i).le (f.fromPush_mem h)) (map_zero _).symm)⟩

variable {X} in
theorem Large.ord_jet {a} (h : Large X a) (z : Size S) (E : (X.prod X).Mod) [Module.Finite (X.prod X).A E] (r : (e₂).GoodFrom E 0) :
    ClassSpace.ord R ((z.jet X a).obj E) = twist (X := X.prod X) (a • e.unit z.u, a • e.unit z.u) (.ord R E * ClassSpace.pull (X.fst X) (twist (a • e.unit z.u) (.ord R (layers X z.t)))) := by
  have back : (outer X X).comp (graph (X.fst X)) = .id _ := Map.prod_ext (by simp [← Map.comp_assoc]) (by simp [← Map.comp_assoc])
  refine (push_ord_good R (outer X X) outer_cone (((thicken (X.fst X) (e.thick z.t)).obj E).twist _) (h.lift z r)).symm.trans ?_
  rw [← twist_ord, ord_thicken, ← push_twist, push_push, back, push_id, pull_twist, mul_twist, twist_twist, add_comm]; rfl

variable {X} in
theorem Coords.isDiff {z : Size S} {W : Type} [Fintype W] [DecidableEq W] {E : (X.prod X).Mod} [Module.Finite (X.prod X).A E] {ν : E →ₗ[(X.prod X).A] W → (X.prod X).A} {a b c : ℕ}
    (h : ∀ j, Coords e₂ (.id _) (.id _) E ν 0 ((z.axes₂ X).val j ^ c))
    (deg : ∀ {g : X.G × X.G} {m}, m ∈ E.deg g → ∀ w, ν m w ∈ (X.prod X).deg (g.1 + a • e.unit z.u, g.2 + b • e.unit z.u)) :
    IsDiff (z.axes₂ X) (c + a + b) (card W) (ClassSpace.ord R E) := by
  let B := E.sub ((e₂).above E 0)
  rw [← ord_of_isoOn (E.incl ((e₂).above E 0)) (.mk (.of_injective Subtype.val_injective) ((e₂).surjOn_of_cone _ fun _ c m k => ⟨⟨m, (e₂).mem_above k c⟩, rfl⟩))]
  refine IsBundle.isDiff (isBundle_of fun j => ?_) (by simp)
  obtain ⟨ι, ψ, v, lin, mem, sum⟩ := h j
  obtain ⟨p, q, eq⟩ := axes₂_val (X := X) z j
  simp only [Map.id_ring, RingHom.id_apply, add_zero] at lin mem sum
  let n (w) : B := ⟨∑ i, ψ i (Pi.single w 1) • v i, sum_mem fun i _ => have ⟨_, c, m⟩ := mem i; Submodule.smul_mem _ _ (mem_above m c)⟩
  let s (a b : ℕ) := (X.snd X).ring ((z.axes X).val q ^ b) * (X.fst X).ring ((z.axes X).val p ^ a)
  let δ : (X.prod X).G := (a • e.unit z.u, b • e.unit z.u)
  refine ⟨.of W, fun w => ((z.axes₂ X).val j ^ (a + b) * s a b) • B.proj (c • (z.axes₂ X).deg - δ) (n w),
    fun w => ((z.axes₂ X).val j ^ c * s b a) • LinearMap.proj (φ := fun _ => (X.prod X).A) w ∘ₗ ν ∘ₗ Submodule.subtype _, le_rfl,
    fun w => B.smul_mem' ((X.prod X).mul_mem ((X.prod X).pow_mem ((z.axes₂ X).mem j) _) (show s a b ∈ (X.prod X).deg δ from
      box_mem (X.pow_mem ((z.axes X).mem p) a) (X.pow_mem ((z.axes X).mem q) b)) rfl) (B.proj_mem _ _) (by module), fun m => ?_⟩
  have key : ∑ w, ν m w • B.proj (c • (z.axes₂ X).deg - δ) (n w) = (z.axes₂ X).val j ^ c • m := by
    refine B.induction (fun g m k => ?_) (fun _ _ a b => by rw [Submodule.coe_add]; simp only [map_add, Pi.add_apply, add_smul, sum_add_distrib, a, b, smul_add]) m
    by_cases cone : g ∈ (e₂).cone
    swap; obtain rfl : m = 0 := Subtype.ext ((E.proj_of_mem k).symm.trans ((e₂).proj_above m.2 (by rwa [sub_zero]))); simp
    have : ∑ w, ν m w • n w = (z.axes₂ X).val j ^ c • m := Subtype.ext <| (Submodule.coe_sum ..).trans <| .trans (by
      conv_rhs => rw [pi_eq_sum_univ' (ν m)]
      change ∑ w, ν m w • ∑ i, ψ i (Pi.single w 1) • v i = _
      simp only [smul_sum, map_sum, lin, sum_smul, mul_smul]; exact sum_comm) (sum g cone m k)
    rw [← B.proj_of_mem (B.smul_mem ((X.prod X).pow_mem ((z.axes₂ X).mem j) c) k), ← this, map_sum]
    exact sum_congr rfl fun w _ => by rw [B.proj_smul (show ν m w ∈ (X.prod X).deg (g + δ) from deg k w), add_comm _ g, add_sub_add_left_eq_sub]
  rw [show 2 * (c + a + b) = c + 2 * (a + b) + c by ring, pow_add _ _ c, mul_smul _ _ m, ← key, smul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  change (_ * s b a) * ν m w * _ = _
  simp only [s, eq, map_pow]; ring_nf

variable {X} in
theorem Model.unfold_mem {J a h l} {β : Type} [Fintype β] {b : Module.Basis β Qbar (X.deg (a + a))} {E : (X.prod X).Mod} {ν : E →ₗ[(X.prod X).A] (Fin l → β) → _}
    (M : Model J b h ν) {g : X.G × X.G} {ξ} (k : ξ ∈ (middle a E).deg g) (w) : unfold b ν ξ w ∈ (X.prod X).deg (g.1 + a, g.2 + a + h) := by
  have := (outer X X).fromPush_mem k
  rw [outer_deg] at this
  exact pull_induction (C := fun ξ => spread b ν ξ w ∈ (X.prod X).deg (g.1 + a, g.2 + a + h)) this
    (fun x a _ b => by rw [spread_apply]; exact box_mem a (evalFst_mem _ (M.mem b _))) fun _ _ a b => by rw [map_add]; exact add_mem a b

set_option maxHeartbeats 800000

theorem eventually_ord_model : ∀ᶠ a in Filter.atTop, ∀ l : ℕ, ∃ c C, ∀ (z : Size S) (m : z.Middle X a) (ρ : ℝ), card m.β ≤ ρ → z.rank ≤ ρ → ∃ V : X.Mod,
    X.BundleOfRank V (z.rank ^ (l + 1)) ∧ IsBundle (z.axes X) c (C * ρ ^ (l + 1)) V ∧
      IsDiff (z.axes₂ X) c (C * ρ ^ l) (ClassSpace.ord R (z.const.model m l).1 + (-1 : ℝ) ^ l • CorrespondenceSpace.mult (.ord R V)) := by
  obtain ⟨c₀, C₀, lay⟩ := exists_layers X
  filter_upwards [eventually_large X, eventually_middle X] with a large mid l
  have bundle (z : Size S) {ρ : ℝ} (k : z.rank ≤ ρ) (n : ℕ) : IsBundle (z.axes X) (c₀ + n) (|C₀| * ρ) ((layers X z.t).twist (n • e.unit z.u)) := by
    simpa only [natCast_zsmul] using! ((lay z).mono (N' := |C₀| * ρ) le_rfl (by grw [le_abs_self C₀, k])).twist n
  have tw (g h : X.G) (y : ClassSpace X R) : twist (X := X.prod X) (g, h) (CorrespondenceSpace.mult y) = CorrespondenceSpace.mult (twist (g + h) y) := by rw [CorrespondenceSpace.mult_def, CorrespondenceSpace.mult_def, ← push_twist]; rfl
  induction l with
  | zero =>
    refine ⟨c₀ + (a + a), |C₀| + 1, fun z m ρ _ k => ⟨(layers X z.t).twist ((a + a) • e.unit z.u), by simpa using bundleOfRank_layers X z,
      (bundle z k (a + a)).mono le_rfl (by rw [zero_add, pow_one]; nlinarith [(Nat.cast_nonneg _).trans k]), ?_⟩⟩
    convert (((isBundle_O (x := z.axes₂ X)).twist a).isDiff (R := R) zero_le_one).mono (c' := c₀ + (a + a)) (N' := (|C₀| + 1) * ρ ^ 0) (by omega) (by simp) using 1
    rw [natCast_zsmul, pow_zero, one_smul, ← twist_ord, add_smul, ← tw, ← ord_thick, twist_ord]
    exact (ord_short (large.short_thick z).out .of_finite).symm
  | succ l ih =>
    obtain ⟨c, C, ih⟩ := ih
    obtain ⟨d, mid⟩ := mid l
    refine ⟨c + (c₀ + 3 * a) + (d + a + (l + 2) * a), 1 + C * |C₀|, fun z m ρ size k => ?_⟩
    have pos := (Nat.cast_nonneg _).trans k
    obtain ⟨V, rank, hV, diff⟩ := ih z m ρ size k
    obtain ⟨_, good, M⟩ := large.model z.const m l
    have := rank.1.1
    have := finite_outer (((X.snd (X.prod X)).pull (z.const.model m l).1).twist (a • e.unit z.u, a • e.unit z.u, a • e.unit z.u))
    refine ⟨V.tensor ((layers X z.t).twist ((3 * a) • e.unit z.u)), rank.tensor (bundleOfRank_layers X z),
      (hV.tensor (bundle z k (3 * a))).mono le_self_add (by linear_combination pow_nonneg pos (l + 2)), ?_⟩
    have x := (Coords.isDiff R (z := z) (a := a) (b := (l + 2) * a) (mid z.const m) fun h w => (X.prod X).O.mem_of_eq (M.unfold_mem h w) (Prod.ext rfl (by dsimp only; module))).mono
      (le_add_self (b := c + (c₀ + 3 * a))) (N' := ρ ^ (l + 1)) (by simpa using pow_le_pow_left₀ (by simp) size _)
    have y := diff.mul (((bundle z k a).pull_of (X.fst X) (y := z.axes₂ X) fun j => have ⟨p, q, h⟩ := axes₂_val (X := X) z j
      ⟨p, _, (X.prod X).O.mem_of_eq ((X.snd X).map_mem ((z.axes X).mem q)) (Prod.ext (sub_self _).symm (sub_zero _).symm), h⟩).twist a)
    have mul := ord_mul_bundle (R := R) (W := V) (V := (layers X z.t).twist ((3 * a) • e.unit z.u)) .of_finite (bundleOfRank_layers X z).1
    convert x.add (y.neg.mono (by omega) le_rfl) using 1; ring_nf
    rw [ord_short (large.step z.const m l).out .of_finite, large.ord_jet R z _ good, ← mul, natCast_zsmul,
      ← twist_ord _ ((X.fst X).pull _), ← pull_ord_of_acyclic _ .of_finite (RightExact.acyclic_of_flatOn (bundle z k a).flatOn (Set.mapsTo_univ _ _)), ← twist_ord, ← twist_ord]
    have : CorrespondenceSpace.mult (.ord R V * twist ((3 * a) • e.unit z.u) (.ord R (layers X z.t))) = twist (X := X.prod X) (a • e.unit z.u, a • e.unit z.u)
        (CorrespondenceSpace.mult (.ord R V) * pull (X.fst X) (twist (a • e.unit z.u) (.ord R (layers X z.t)))) := by
      rw [mul_comm (CorrespondenceSpace.mult _), CorrespondenceSpace.mult_def (.ord R V), ← push_pull_mul, pull_pull, Map.fst_pair, pull_id, ← CorrespondenceSpace.mult_def, tw, twist_mul, twist_twist, mul_twist, mul_comm (ClassSpace.ord R V)]
      congr 3; module
    rw [this, mul_twist (a • (z.axes₂ X).deg), show a • (z.axes₂ X).deg = (a • e.unit z.u, a • e.unit z.u) from rfl, add_mul, smul_mul_assoc, map_add, map_smul]
    module

theorem exists_diagonal : ∃ (c : ℕ) (C : ℝ), ∀ u : S.ι → ℕ, (∀ i, 0 < u i) → ∃ (r : ℕ) (V : X.Mod) (B B' : (X.prod X).Mod),
    0 < r ∧ X.BundleOfRank V r ∧ IsBundle (e.axes u) c (C * r) V ∧
    (∀ E ∈ [B, B'], Module.Finite (X.prod X).A E ∧ IsBundle (Embedded.axes (X := X.prod X) inferInstance (Sum.elim u u)) c (C * r / S.vol (u ·)) E) ∧
    CorrespondenceSpace.mult (ClassSpace.ord R V) = ClassSpace.ord R B - ClassSpace.ord R B' := by
  obtain ⟨a, large, model, main⟩ := ((eventually_large X).and ((eventually_model X).and (eventually_ord_model X R))).exists
  obtain ⟨l, ⟨d, model⟩, even⟩ := (model.and_frequently Nat.frequently_even).exists
  obtain ⟨c, C, main⟩ := main l
  obtain ⟨K, size⟩ := exists_card_middle X a
  let A : ℝ := |K| * ∏ i, ((S.factor i).d.factorial : ℝ) + 1
  refine ⟨c + (d + a + (l + 1) * a), |C| * A ^ (l + 1) ⊔ (|C| + 1) * A ^ l * ∏ i, ((S.factor i).d.factorial : ℝ), fun u pos => ?_⟩
  let z : Size S := ⟨u, u, pos, le_rfl⟩
  obtain ⟨m⟩ : Nonempty (z.Middle X a) := inferInstance
  have vol : z.vol ≤ (∏ i, ((S.factor i).d.factorial : ℝ)) * z.rank := by
    rw [Size.rank, Nat.cast_prod, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have := (Nat.pow_succ_le_ascFactorial (u i - 1 + 1) (S.factor i).d).trans_eq (Nat.ascFactorial_eq_factorial_mul_choose ..)
    rw [Nat.sub_add_cancel (pos i)] at this
    exact (Nat.cast_pow ..).symm.trans_le ((Nat.cast_le.2 this).trans_eq (Nat.cast_mul ..))
  have p := z.vol_pos
  have le : card m.β ≤ A * z.rank := (size z m).trans <| (mul_le_mul (le_abs_self K) vol p.le (abs_nonneg K)).trans (by simp [A, add_mul, mul_assoc])
  obtain ⟨V, rank, hV, diff⟩ := main z m _ le (le_mul_of_one_le_left (by simp) (le_add_of_nonneg_left (by positivity)))
  obtain ⟨_, -, M⟩ := large.model z.const m l
  have x := (Coords.isDiff R (z := z) (a := a) (b := (l + 1) * a) (model z.const m) fun h w => mul_smul (l + 1) a (e.unit u) ▸ M.mem h w).mono
    (le_add_self (b := c)) (N' := (A * z.rank) ^ l) (by simpa using pow_le_pow_left₀ (by simp) le _)
  have := (diff.mono le_self_add le_rfl).add x.neg
  rw [even.neg_one_pow, one_smul, add_neg_cancel_comm] at this
  obtain ⟨B, B', h, q⟩ := this
  refine ⟨z.rank ^ (l + 1), V, B, B', pow_pos (prod_pos fun _ _ => Nat.choose_pos le_add_self) _, rank, hV.mono le_self_add ?_, fun E m => (h E m).imp_right (·.mono le_rfl ?_), q⟩
  · grw [← le_sup_left, ← le_abs_self]; simp [mul_pow, mul_assoc]
  · refine (le_div_iff₀ p).2 ?_
    grw [← le_sup_right]
    calc _ ≤ (|C| * (A * z.rank) ^ l + (A * z.rank) ^ l) * ((∏ i, ((S.factor i).d.factorial : ℝ)) * z.rank) := by gcongr; exact le_abs_self C
      _ = _ := by push_cast; ring

end GaussianVarieties.Jets
