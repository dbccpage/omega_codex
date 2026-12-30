import Gln.GaussianModel.Varieties.Fibre.LargePlace.FrobeniusDirectImage
import Gln.GaussianModel.Varieties.Fibre.LargePlace.AdditiveFunctions

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent
open scoped CategoryTheory Kronecker
open Fintype (card)

variable {A I K ι : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Ring K] {w w' : I → Type} [∀ i, Fintype (w i)] [∀ i, DecidableEq (w i)]
  [∀ i, Fintype (w' i)] [∀ i, DecidableEq (w' i)] {p : I → ℕ} {θ : Action A K K w} {θ' : Action A K K w'}

theorem exists_section {P P' : Type} [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P'] (f : P →ₗ[A] P') {W : Submodule A P} {W' : Submodule A P'} {x} (h : Summand W' x)
    (le : W.map f ≤ W') (sat : ∀ r ≠ (0 : A), ∀ y ∈ W', r • y ∈ W.map f → y ∈ W.map f) : ∃ h : P' →ₗ[A] P, ∀ x ∈ W, x + h (f x) ∈ W ⊓ f.ker := by
  obtain ⟨_, _, -, π, proj⟩ := h
  obtain ⟨g, back⟩ := exists_retraction (Submodule.inclusion_injective le) fun r n y => by simpa [Submodule.range_inclusion] using sat r n y y.2
  have := Projective.of_split _ g (LinearMap.ext back)
  obtain ⟨s, z⟩ := (f.submoduleMap W).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (f.submoduleMap_surjective W))
  refine ⟨-W.subtype ∘ₗ s ∘ₗ g ∘ₗ proj.codRestrict, fun x m => ⟨add_mem m (neg_mem (s _).2), ?_⟩⟩
  have := congr(($((congr($z (g _)).trans (congrArg g (proj.codRestrict_apply_cod _))).trans (back ⟨f x, x, m, rfl⟩))).1)
  exact (map_add ..).trans ((congrArg _ ((map_neg ..).trans (congrArg _ this))).trans (add_neg_cancel _))

theorem Action.injOn {P P' : I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, AddCommGroup (P' i)] [∀ i, Module A (P' i)] {f : ∀ i, P i →ₗ[A] P' i} {W : ∀ i, Submodule A (P i)}
    (inj : ∀ i, Injective (f i)) (b : Bounded w fun i => (W i).map (f i)) : Set.BijOn (push (Q := K) (w := w) K f) (θ.span W) (θ.span fun i => .map (f i) (W i)) :=
  ⟨fun s m => (θ.map_span f).le ⟨s, m, rfl⟩, LinearMap.injOn_of_disjoint_ker subset_rfl <| LinearMap.disjoint_ker.2 fun _ m z => θ.span_bot.le <|
    θ.span_mono (E := fun i => W i ⊓ (f i).ker) (F := fun _ => ⊥) (fun i _ k => inj i (k.2.trans (map_zero _).symm)) <| θ.mem_of_push (fun i => exists_section (f i) (b.choose_spec i) le_rfl fun _ _ _ k _ => k) m z,
    (θ.map_span f).ge⟩

namespace Action
variable {P P' : I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, AddCommGroup (P' i)] [∀ i, Module A (P' i)] [Fintype ι] (θ)

theorem push_push {P'' : I → Type} [∀ i, AddCommGroup (P'' i)] [∀ i, Module A (P'' i)] (f : ∀ i, P' i →ₗ[A] P'' i) (g : ∀ i, P i →ₗ[A] P' i) (s : Fun A K w P) :
    push K f (push K g s) = push K (fun i => f i ∘ₗ g i) s := rfl

theorem push_eq_zero {f : ∀ i, P i →ₗ[A] P' i} {W s} (m : s ∈ θ.span W) (z : ∀ i, ∀ x ∈ W i, f i x = 0) : push K f s = 0 := θ.span_bot.le (θ.push_mem z m)

theorem exists_pi {W : ι → ∀ i, Submodule A (P i)} {c : ι → Fun A K w P} (m : ∀ t, c t ∈ θ.span (W t)) :
    ∃ s ∈ θ.span fun i => .pi .univ (W · i), ∀ t, push K (fun _ => .proj t) s = c t := by
  classical
  refine ⟨∑ t, push K (fun i => .single A (fun _ => P i) t) (c t), sum_mem fun t _ => θ.push_mem (fun i => Submodule.le_comap_single_pi (W · i)) (m t), fun t => ?_⟩
  simp only [map_sum, push_push]
  exact (Fintype.sum_eq_single t fun u n => θ.push_eq_zero (m u) (by simp [n.symm])).trans (θ.push_congr (g := fun _ => .id) (m t) (by simp))

theorem pi_ext {W : ∀ i, Submodule A (ι → P i)} {s} (m : s ∈ θ.span W) (z : ∀ t, push K (fun _ => .proj t) s = 0) : s = 0 := by
  classical
  exact (θ.push_congr (f := fun _ => .id) m (by simp [univ_sum_single])).trans <| (θ.push_sum univ (fun t i => .single A (fun _ => P i) t ∘ₗ .proj t) m).trans <|
    sum_eq_zero fun t _ => congrArg (push K fun i => .single A (fun _ => P i) t) (z t)

theorem projective {W : ∀ i, Submodule A (P i)} (c : Coords ι w W) : Module.Finite K (θ.span W) ∧ Projective K (θ.span W) := by
  let f : (ι → K) →ₗ[K] θ.span W := ∑ j, (θ.pure (c.vec j)).codRestrict _ (θ.pure_mem (c.mem j)) ∘ₗ .proj j
  let g : θ.span W →ₗ[K] ι → K := .funLeft K K c.cov ∘ₗ Submodule.subtype _
  have (s : _) : f (g s) = s := Subtype.ext (by simpa [f, g] using θ.expand c s.2)
  exact ⟨.of_surjective f (RightInverse.surjective this), .of_split g f (LinearMap.ext this)⟩

end Action

variable [Algebra A Qbar] [Algebra Qbar K] {S : Blocks} {X : Variety A} [e : Embedded X S] {Z : Variety Qbar} [e' : Embedded Z S] {E F G : I → X.Mod} {N : Z.Rep K}
  {val : N →ₗ[K] Fun A K w (E ·)}

variable (w) in
abbrev size (i : I) : ℝ := card (w i)

theorem Nice.summand {M : X.Mod} (h : Nice M) {g} (c : g ∈ e.cone) : Summand (M.deg g) (finrank A (M.deg g)) := have ⟨_, _⟩ := h.free c; summand_deg M le_rfl

theorem Big.bounded (b : Big p (size w) E) {g : I → X.G} (s : Slow p g) : Bounded w fun i => (E i).deg (g i) := have ⟨c, h⟩ := s
  (b.le c).imp fun _ l i => have ⟨v, z, k⟩ := h i; ((b.nice i).summand (s.cone i)).mono (z ▸ l i v k)

theorem Shows.good (h : Realises p θ E val) (n : ∀ i, Nice (E i)) : e'.GoodFrom N.toMod 0 := e'.goodFrom_of_koszul fun v k _ c m z => by
  let x (i) := e.powers (p i) k
  let δ (i) : End A (Finset (S.factor k).Var → E i) := (Koszul.d (x i).val).restrictScalars A
  let W (i) := Submodule.pi .univ fun T : Finset (S.factor k).Var => (E i).deg (p i • e.unit (v + #T • Pi.single k 1))
  have eq (i) : W i = (total (E i) (x i)).deg (p i • e.unit v) := SetLike.ext fun c => .trans (forall_congr' fun T => by
    simp only [Set.mem_univ, true_imp_iff, e.unit_plus, e.unit_times, e.unit_single, smul_add, smul_comm (p i)]; rfl) Mod.mem_pi.symm
  have d {s} (m : s ∈ θ.span W) {c : _ → N} (z : ∀ T, push K (fun _ => .proj T) s = val (c T)) (T) :
      push K (fun _ => .proj T) (push K δ s) = val (Koszul.d (e'.system k).val c T) := by
    have (j : _) : val (Koszul.sign j T • (e'.system k).val j • c (T.erase j)) = push K (fun i => Koszul.sign j T • Algebra.lsmul A A (E i) ((x i).val j) ∘ₗ .proj (T.erase j)) s := by
      rw [map_zsmul, ← e.change_system e', h.smul, ← z]
      exact (map_zsmul (AddMonoidHom.mk' (push K · s) (θ.push_add · · m)) _ fun i => Algebra.lsmul A A (E i) ((x i).val j) ∘ₗ .proj (T.erase j)).symm
    simp only [Koszul.d_apply, map_sum, this]
    rw [← θ.push_sum _ _ m, Action.push_push]
    exact θ.push_congr m (.of_forall fun i c _ => (Koszul.d_apply (x i).val c T).trans (by simp))
  obtain ⟨s, hs, proj⟩ := θ.exists_pi fun T => (h.bij (v + #T • Pi.single k 1)).mapsTo (x := c T)
    (N.mem_of_eq (m.mem T) (by rw [e'.unit_plus, e'.unit_times, e'.unit_single]; simp))
  have ex (i) : W i ⊓ (δ i).ker = (W i).map (δ i) := eq i ▸ le_antisymm
    (fun c m => Mod.exists_preimage (totalD (E i) (x i)) m.1 ((n i).exists_total (x i) (by simp [x, ← e.unit_single]) (e.smul_mem_cone ..) m.1 m.2))
    (Submodule.map_le_iff_le_comap.2 fun c m => ⟨(totalD (E i) (x i)).map_mem m, Koszul.d_d (x i).val c⟩)
  have cone (i) : p i • e.unit v ∈ e.cone := e.smul_mem_cone ..
  have nice (i) : Nice (total (E i) (x i)) := nice_pi fun _ => (n i).twist (nsmul_mem (by simp [x, ← e.unit_single]) _)
  obtain ⟨t, ht, rfl⟩ := (θ.map_span δ).ge <| θ.span_mono (ex · |>.le) <| θ.mem_of_push (fun i => exists_section (δ i) (W' := W i) (eq i ▸ (nice i).summand (cone i))
    ((ex i).ge.trans inf_le_left) fun r ne c m z => (ex i).le ⟨m, (nice i).flat (cone i) ((totalD ..).map_mem ((eq i).le m)) ne (((δ i).map_smul r c).symm.trans ((ex i).ge z).2)⟩)
    hs (θ.pi_ext ((θ.map_span δ).le ⟨s, hs, rfl⟩) fun T => (d hs proj T).trans (congr(val ($z T)).trans (map_zero _)))
  choose b hb eq using fun T => (h.bij (v + #T • Pi.single k 1)).surjOn (θ.push_mem (E := W) (f := fun _ => .proj T) (fun _ _ m => m T trivial) ht)
  refine ⟨b, funext fun T => (h.bij (v + #T • Pi.single k 1)).injOn (sum_mem (t := T) fun j n => zsmul_mem (N.smul_mem' ((e'.system k).mem j) (hb _) ?_) _)
    (N.mem_of_eq (m.mem T) ?_) ((d ht (eq · |>.symm) T).symm.trans (proj T))⟩ <;> simp only [e'.unit_plus, e'.unit_times, e'.unit_single]
  · rw [← card_erase_add_one n]; module
  · simp

theorem Shows.fine (h : Realises p θ E val) (b : Big p (size w) E) (v) : N.Fine (e'.unit v) ∧ Nonempty (N.Part (e'.unit v) ≃ₗ[K] θ.span fun i => (E i).deg (p i • e.unit v)) := by
  obtain ⟨_, ⟨c⟩⟩ := (b.bounded (slow_prime v)).coords
  obtain ⟨_, _⟩ := θ.projective c
  let f := LinearEquiv.ofBijective ((val ∘ₗ N.fromPart (e'.unit v)).codRestrict _ fun m => (h.bij v).mapsTo m.mem)
    ⟨fun m n z => Rep.Part.ext ((h.bij v).injOn m.mem n.mem congr(($z).1)), fun s => have ⟨m, k, z⟩ := (h.bij v).surjOn s.2; ⟨⟨m, k⟩, Subtype.ext z⟩⟩
  exact ⟨.of_good ((h.good b.nice).good v (zero_add _)) (.equiv f.symm) (.of_equiv f.symm), ⟨f⟩⟩

theorem Shows.regular (h : Realises p θ E val) (b : Big p (size w) E) {f g} (c : f ∈ e'.cone) (d : g ∈ e'.cone) : N.RegularFrom f g := fun n =>
  have ⟨v, z⟩ := e'.mem_cone.1 (add_mem d (nsmul_mem c n)); z ▸ (h.fine b v).1

theorem Shows.isSheaf (h : Realises p θ E val) (b : Big p (size w) E) : N.IsSheaf :=
  ⟨_, 0, (e'.polarises (u := 1) fun _ => one_pos).ample, h.regular b (e'.unit_mem_cone 1) (zero_mem _)⟩

namespace Action.HasLargeCharacteristic
variable [Norm K] [Neumann K] (H : θ.HasLargeCharacteristic p)

variable (Z E) in
def cl : ClassSpace Z K := (H.exists_sheaf Z E).choose.cl

theorem cl_eq {V : Type} [AddCommGroup V] [Module K V] {val : N →ₗ[K] V} {T} {Φ : X.A → _} (h : Shows val T Φ) (t : Fun A K w (E ·) →ₗ[K] V)
    (bij : ∀ v, Set.BijOn t (θ.span fun i => (E i).deg (p i • e.unit v)) (T v)) (comm : ∀ s f, t (mul K E (f ^ p ·) s) = Φ f (t s)) : H.cl Z E = N.cl :=
  have ⟨low, _, r⟩ := (H.exists_sheaf Z E).choose_spec; (r.like h low t bij fun _ s _ => comm s).cl

theorem cl_of (h : Realises p θ E val) : H.cl Z E = N.cl := H.cl_eq h .id (fun _ => Set.bijOn_id _) fun _ _ => rfl

theorem cl_twist (v) : H.cl Z (fun i => (E i).twist (p i • e.unit v)) = ClassSpace.twist (e'.unit v) (H.cl Z E) := by
  obtain ⟨N, -, val, h⟩ := H.exists_sheaf Z E
  rw [H.cl_of h, ClassSpace.twist_cl]
  exact H.cl_of (E := fun i => (E i).twist (p i • e.unit v)) (N := N.twist (e'.unit v)) (val := val) ⟨fun u => by simpa only [e'.unit_plus, e.unit_plus, smul_add] using! h.bij (u + v), h.smul⟩

variable (Z) in
theorem sums : Sums (X := X) p (size w) (H.cl Z) := fun E F G b s => by
  choose i π x using (s · |>.out)
  obtain ⟨⟨L, lL, vL, hL⟩, ⟨M, lM, vM, hM⟩, N, -, vN, hN⟩ := H.exists_sheaf Z E, H.exists_sheaf Z F, H.exists_sheaf Z G
  have comm {E F : I → X.Mod} (u : ∀ i, E i ⟶ F i) (s : Fun A K w _) (f) : push K (fun i => (u i).hom.restrictScalars A) (mul K E f s) =
      mul K F f (push K (fun i => (u i).hom.restrictScalars A) s) := by simp only [mul, push_push]; congr! 3; ext; simp
  obtain ⟨f, hf⟩ := hL.exists_map hM lL _ (fun _ _ => θ.push_mem fun j _ => (i j).map_mem) fun _ s _ _ => comm i s _
  obtain ⟨g, hg⟩ := hM.exists_map hN lM _ (fun _ _ => θ.push_mem fun j _ => (π j).map_mem) fun _ s _ _ => comm π s _
  dsimp only
  rw [H.cl_of hL, H.cl_of hM, H.cl_of hN]
  refine (Rep.Short.of_shortExact f g (Embedded.Short.of (i := f.mod) (π := g.mod) (hM.good b.nice) (hN.good (s · |>.right)) (fun m => ?_) ?_).out).cl (hL.isSheaf (b.seq s).1) (hN.isSheaf (b.seq s).2)
  · refine lL.induction m (fun v m k => ?_) (by simp +contextual)
    exact (hN.bij v).injOn (g.map_mem (f.map_mem k)) (zero_mem _) <| by
      rw [hg, hf, push_push, map_zero]; exact θ.push_eq_zero ((hL.bij v).mapsTo k) fun j m _ => (x j).zero m
  rintro _ ⟨v, rfl⟩
  have cone (j) : p j • e.unit v ∈ e.cone := e.smul_mem_cone ..
  have ex (j) := (x j).exactAt (cone j)
  have onto (j) : (G j).deg _ ≤ ((F j).deg _).map ((π j).hom.restrictScalars A) := fun m k => Mod.exists_preimage (π j) k ((ex j).onto m k)
  refine ⟨fun m k z => (hL.bij v).injOn k (zero_mem _) ?_, fun m k z => ?_, fun m k => ?_⟩
  · refine (θ.span_bot.le (θ.span_mono (by exact fun j m k => (ex j).inj m k.1 k.2) (θ.mem_of_push (fun j => exists_section ((i j).hom.restrictScalars A) ((b.nice j).summand (cone j))
      (Submodule.map_le_iff_le_comap.2 fun _ => (i j).map_mem) fun r n m k ⟨y, _, z⟩ => ?_) ((hL.bij v).mapsTo k) (by rw [← hf, z, map_zero])))).trans (map_zero _).symm
    exact Mod.exists_preimage (i j) k ((ex j).exact m k ((s j).right.flat (cone j) ((π j).map_mem k) n (by rw [← (π j).hom.map_smul_of_tower, ← z]; exact (x j).zero y)))
  · obtain ⟨t, ht, z⟩ := (θ.map_span (E := fun j => (E j).deg (p j • e.unit v)) fun j => (i j).hom.restrictScalars A).ge <| θ.span_mono (by exact fun j m k => Mod.exists_preimage (i j) k.1 ((ex j).exact m k.1 k.2)) <|
      θ.mem_of_push (fun j => exists_section ((π j).hom.restrictScalars A) ((s j).right.summand (cone j)) (Submodule.map_le_iff_le_comap.2 fun _ => (π j).map_mem)
        fun _ _ _ k _ => onto j k) ((hM.bij v).mapsTo k) (by rw [← hg, z, map_zero])
    obtain ⟨n, l, rfl⟩ := (hL.bij v).surjOn ht
    exact ⟨n, (hM.bij v).injOn (f.map_mem l) k ((hf n).trans z)⟩
  · obtain ⟨t, ht, z⟩ := (θ.map_span _).ge (θ.span_mono onto ((hN.bij v).mapsTo k))
    obtain ⟨n, l, rfl⟩ := (hM.bij v).surjOn ht
    exact ⟨n, (hN.bij v).injOn (g.map_mem l) k ((hg n).trans z)⟩

theorem cl_copies (H' : θ'.HasLargeCharacteristic p) {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] (σ : ∀ i, w' i ≃ w i × ι i)
    (eq : ∀ m, θ'.op (fun i => (m i ⊗ₖ 1).submatrix (σ i) (σ i)) = θ.op m) (b : Big p (size w) E) : H'.cl Z (fun i => .pi fun _ : ι i => E i) = H.cl Z E := by
  obtain ⟨N, -, val, h⟩ := H.exists_sheaf Z E
  let cov (l : ∀ i, w i → Dual A (E i)) (i x) : Dual A (ι i → E i) := l i (σ i x).1 ∘ₗ .proj (σ i x).2
  let vec (v : ∀ i, w i → E i) (i x) : ι i → E i := Pi.single (σ i x).2 (v i (σ i x).1)
  have pure (v q) : LinearMap.funLeft K K cov (θ'.pure (vec v) q) = θ.pure v q := funext fun l => by
    rw [θ.pure_apply, ← eq]; refine congrArg (θ'.op · q) ?_; ext; simp [cov, vec, Pi.single_apply, Matrix.one_apply, apply_ite (l _ _)]
  refine (H'.cl_eq h (.funLeft K K cov) (fun v => ?_) fun _ _ => rfl).trans (H.cl_of h).symm
  obtain ⟨n, ⟨c⟩⟩ := (b.bounded (slow_prime v)).coords
  let C : Coords (Fin n) w' fun i => (Mod.pi fun _ : ι i => E i).deg (p i • e.unit v) := ⟨vec ∘ c.vec, cov ∘ c.cov,
    fun j i x => (Mod.piIncl (fun _ : ι i => E i) _).map_mem (c.mem ..), fun i (m : _ → E i) k => funext fun a => .trans (by
      simp [← (σ i).symm.sum_comp, cov, vec, Fintype.sum_prod_type, Pi.single_apply, Finset.sum_apply (M := fun _ : ι i => E i)]) (c.sum i _ (Mod.mem_pi.1 k a))⟩
  refine ⟨fun s m => ?_, fun s m t k z => ?_, fun s m => ⟨∑ j, θ'.pure (vec (c.vec j)) (s (c.cov j)), sum_mem fun j _ => θ'.pure_mem (C.mem j) _, ?_⟩⟩
  · rw [← θ'.expand C m, map_sum]; exact sum_mem fun j _ => Set.mem_of_eq_of_mem (pure ..) (θ.pure_mem (c.mem j) _)
  · rw [← θ'.expand C m, ← θ'.expand C k]; exact sum_congr rfl fun j _ => congrArg _ congr($z (c.cov j))
  · exact (map_sum ..).trans ((sum_congr rfl fun _ _ => pure ..).trans (θ.expand c m))

end Action.HasLargeCharacteristic
end GaussianVarieties.Fibre
