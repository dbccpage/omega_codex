import Gln.GaussianModel.Varieties.Contraction.IntersectionNumbers.ThickDiagonalIdeal

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
noncomputable section
namespace GaussianVarieties.Contract
open Filter Module RamanujanBound Function Finset TensorProduct Local Local.Value
open Jets (rlen)
open Fibre (Fun action)

attribute [local irreducible] Value.eval Value.pure Value.map Mod.tensAct Value.sub Value.part Value.mark

variable {A Λ J : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] {G : Local A} [Ring Λ] [BigLength Λ] {S : Blocks} [Fintype J]
  {X : Variety A} [e : Embedded X S] [base : Jets.Base X]

theorem rlen_eq_of_injective_of_image_eq {M M' P : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [AddCommGroup P] [Module Λ P] (f : M →ₗ[Λ] P) (g : M' →ₗ[Λ] P)
    {N : Submodule Λ M} {N' : Submodule Λ M'} (i : ∀ x ∈ N, f x = 0 → x = 0) (j : ∀ x ∈ N', g x = 0 → x = 0) (h : ∀ x ∈ N, ∃ y ∈ N', g y = f x) (k : ∀ y ∈ N', ∃ x ∈ N, f x = g y) :
    rlen Λ N = rlen Λ N' := congrArg ENNReal.toReal <| moduleLength_congr <|
  LinearEquiv.ofInjective (f.domRestrict N) ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (i x x.2 z)) ≪≫ₗ
    .ofEq _ _ (by rw [LinearMap.range_domRestrict, LinearMap.range_domRestrict]; exact (Submodule.map_le_iff_le_comap.2 h).antisymm (Submodule.map_le_iff_le_comap.2 k)) ≪≫ₗ
    (LinearEquiv.ofInjective (g.domRestrict N') ((injective_iff_map_eq_zero _).2 fun x z => Subtype.ext (j x x.2 z))).symm

theorem exists_splitting {P P' : Type} [AddCommGroup P] [Module A P] [AddCommGroup P'] [Module A P'] [Module.Finite A P'] [IsTorsionFree A P'] (g : P →ₗ[A] P')
    (sat : ∀ y, ∀ r ≠ (0 : A), r • y ∈ g.range → y ∈ g.range) : ∃ h : P' →ₗ[A] P, ∀ x, g (h (g x)) = g x := by
  have : IsTorsionFree A (P' ⧸ g.range) := .of_smul_eq_zero fun r => g.range.mkQ_surjective.forall.2 fun f z => or_iff_not_imp_left.2 fun n =>
    (Submodule.Quotient.mk_eq_zero _).2 (sat _ r n ((Submodule.Quotient.mk_eq_zero _).1 z))
  obtain ⟨t, q⟩ := g.range.mkQ.exists_rightInverse_of_surjective g.range.range_mkQ
  obtain ⟨s, k⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  exact ⟨s ∘ₗ (.id - t ∘ₗ g.range.mkQ).codRestrict _ fun f => (Submodule.Quotient.eq _).1 (LinearMap.congr_fun q _).symm,
    fun x => (congrArg Subtype.val (LinearMap.congr_fun k _)).trans (by simp [(Submodule.Quotient.mk_eq_zero g.range).2 ⟨x, rfl⟩])⟩

theorem sum_of_span {P : G.I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] {𝔣 : G.Frame} [G.Has 𝔣] {Q : G.Value Λ} {F : ∀ i, Submodule A (P i)} {x}
    (m : x ∈ (action Q 𝔣).span F) (c : J → 𝔣.Mat fun _ => A) (k : J → Cov P 𝔣) (l : Cov P 𝔣) (h : ∀ i u, ∀ f ∈ F i, ∑ j, ∑ w, c j i u w * k j i w f = l i u f) :
    x l = ∑ j, Q.op (G.mat 𝔣 (c j)) (x (k j)) := by
  have := Fibre.Action.rel _ m (Option.elim · (-1) c) (Option.elim · l k) fun i u f m => by simp [h i u f m, Matrix.one_apply]
  simpa [neg_add_eq_zero, action] using this

section
variable (X) (u : S.ι → ℕ) (n : ℕ) (ι : Type)

def expand : (Index X u n × ι → A) →ₗ[A] ι → X.A := .pi fun i => ∑ p, (LinearMap.proj (p, i)).smulRight (basis X u n p).1
def collect : (ι → X.A) →ₗ[A] Index X u n × ι → A := .pi fun r => dual X u n r.1 ∘ₗ .proj r.2

variable {ι} in
def link (i : ι) : (Index X u n × ι → X.A) →ₗ[A] X.A ⊗[A] X.A := ∑ p, (TensorProduct.mk ..).flip (basis X u n p).1 ∘ₗ .proj (p, i)

variable {X u n ι}

@[simp] theorem expand_apply (c i) : expand X u n ι c i = ∑ p, c (p, i) • (basis X u n p).1 := LinearMap.sum_apply ..
@[simp] theorem link_apply (i : ι) (f) : link X u n i f = ∑ p, f (p, i) ⊗ₜ[A] (basis X u n p).1 := LinearMap.sum_apply ..
@[simp] theorem collect_expand (c) : collect X u n ι (expand X u n ι c) = c := by ext; simp [collect]

theorem expand_collect {f : ι → X.A} (m : ∀ i, f i ∈ X.deg (n • e.unit u)) : expand X u n ι (collect X u n ι f) = f :=
  funext fun i => (expand_apply ..).trans ((sum_dual X u n (f i)).trans (X.O.proj_of_mem (m i)) :)

theorem expand_mem {E : Ord X} (c) : expand X u n _ c ∈ E.deg u n ↔ (fun i => ∑ p, c (p, i) • (basis X u n p).1) ∈ E.set u := by
  rw [funext (expand_apply _)]; exact and_iff_left fun _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (by simp)

theorem link_mem {i : ι} {f} : link X u n i f ∈ e.thick u ↔ ∑ p, (basis X u n p).1 ⊗ₜ[A] f (p, i) ∈ e.thick u := by constructor <;> exact fun h => by simpa using comm_mem_thick h

theorem Ord.mem_omega {E : Ord X} {f} : f ∈ (E.omega n).set u ↔ (∀ φ : Dual A X.A, expand X u n _ (φ ∘ f) ∈ E.deg u n) ∧ ∀ i, link X u n i f ∈ e.thick u :=
  and_congr (forall_congr' fun φ => (expand_mem (φ ∘ f)).symm) (forall_congr' fun _ => link_mem.symm)

end

set_option maxHeartbeats 800000 in
theorem Ord.Pure.exists_maps {E : Ord X} {s a t n d} (h : E.Pure s a) (pos : 0 < t) (hn : a ≤ n) (hd : a ≤ d) {u} (hu : u = t • s) {F : Submodule A (Word X u E.word → X.A)} {π : End A _}
    (eq : E.deg u n = F) (pr : LinearMap.IsProj F π) {ρ : End A (X.A ⊗[A] X.A)}
    (pρ : LinearMap.IsProj (tens₂ (X.deg (d • e.unit u)) (X.deg (n • e.unit u)) ⊓ (e.thick u).restrictScalars A) ρ) : ∃ g g' k k' : End A (Index X u n × Word X u E.word → X.A),
    ∀ f, (∀ r, f r ∈ X.deg (d • e.unit u)) → (∀ r, g f r ∈ X.deg (d • e.unit u) ∧ g' f r ∈ X.deg (d • e.unit u)) ∧
      (∀ φ : Dual A X.A, expand X u n _ (φ ∘ g f) = (1 - π) (expand X u n _ (φ ∘ f))) ∧ (∀ i, link X u n i (g' f) = (1 - ρ) (link X u n i f)) ∧
      f - (k (g f) + k' (g' f)) ∈ (E.omega n).deg u d := by
  have := base.flat
  replace h := h t pos n hn d hd
  rw [← hu] at h
  let V := Submodule.pi .univ fun _ : Index X u n × Word X u E.word => X.deg (d • e.unit u)
  have : Module.Finite A V := .of_fg (Submodule.fg_pi fun _ => X.fg_deg _)
  obtain ⟨p, hp⟩ : ∃ p : _ →ₗ[A] V, ∀ f : V, p f.1 = f :=
    ⟨((X.O.proj _).compLeft _).codRestrict V fun _ _ _ => X.O.proj_mem .., fun f => Subtype.ext (funext fun r => X.O.proj_of_mem (f.2 r trivial))⟩
  obtain ⟨g, hg⟩ : ∃ g : End A V, ∀ (f : V) (φ : Dual A X.A), expand X u n _ (φ ∘ g f) = π (expand X u n _ (φ ∘ f)) := by
    let m := collect X u n _ ∘ₗ π ∘ₗ expand X u n _
    refine ⟨(LinearMap.pi fun r => ∑ s, m (Pi.single s 1) r • .proj s).restrict fun f k r _ => by simpa using sum_mem fun s _ => Submodule.smul_mem _ _ (k s trivial), fun f φ => ?_⟩
    refine (congrArg _ (?_ : _ = m (φ ∘ f))).trans (expand_collect fun i => by simpa using (eq.ge (pr.1 _)).2 i)
    rw [pi_eq_sum_univ' (φ ∘ f.1)]; ext; simp [LinearMap.restrict, LinearMap.codRestrict, mul_comm]
  obtain ⟨g', hg'⟩ : ∃ g : End A V, ∀ (f : V) (i : Word X u E.word), link X u n i (g f) = ρ (link X u n i f) := by
    have k y : (∀ p, evalSnd (dual X u n p) (ρ y) ∈ X.deg (d • e.unit u)) ∧ ∑ p, evalSnd (dual X u n p) (ρ y) ⊗ₜ[A] (basis X u n p).1 = ρ y :=
      tens₂_induction (pρ.1 y).1 (by simp) (fun x m y k => ⟨fun _ => Submodule.smul_mem _ _ m, by simp only [evalSnd_tmul, smul_tmul, ← tmul_sum, sum_dual, X.O.proj_of_mem k]⟩)
        fun _ _ a b => by simpa [add_tmul, sum_add_distrib, a.2, b.2] using fun p => add_mem (a.1 p) (b.1 p)
    refine ⟨(LinearMap.pi fun r : _ × _ => evalSnd (dual X u n r.1) ∘ₗ ρ ∘ₗ link X u n r.2).restrict fun f _ r _ => (k (link X u n r.2 f)).1 r.1, fun f i => ?_⟩
    rw [link_apply]; exact (k (link X u n i f)).2
  let P := ⨅ φ : Dual A X.A, F.comap (expand X u n _ ∘ₗ φ.compLeft _ ∘ₗ V.subtype)
  have mP (f : V) : f ∈ P ↔ ∀ φ : Dual A X.A, expand X u n _ (φ ∘ f) ∈ F := Submodule.mem_iInf _
  clear_value P
  have one (f : V) : f ∈ P ↔ ∀ φ : Dual A X.A, (fun i => ∑ p, φ (f.1 (p, i)) • (basis X u n p).1) ∈ E.set u :=
    (mP f).trans (forall_congr' fun φ => by rw [← SetLike.mem_coe, ← eq, expand_mem]; rfl)
  have two (f : V) : g' f = f ↔ ∀ i : Word X u E.word, link X u n i f ∈ e.thick u := ⟨fun q i => q ▸ hg' f i ▸ (pρ.1 _).2, fun m => Subtype.ext <| funext fun r => by
    simpa using congrArg (evalSnd (dual X u n r.1)) ((hg' f r.2).trans (pρ.2 _ ⟨link_apply r.2 f.1 ▸ sum_mem fun _ _ => tmul_mem (f.2 _ trivial) (by simp), m _⟩))⟩
  have idem f : g' (g' f) = g' f := (two _).2 fun i => hg' f i ▸ (pρ.1 _).2
  obtain ⟨k, hk⟩ := exists_splitting ((1 - g') ∘ₗ P.subtype) fun y r r0 ⟨x, q⟩ => by
    change x.1 - g' x = _ at q
    obtain ⟨a, ⟨a₁, a₂⟩, b, ⟨b₁, b₂⟩, s⟩ := h y (y.2 · trivial) r r0 ⟨x.1, ⟨(x.1.2 · trivial), (one _).1 x.2⟩, g' (-x),
      ⟨((g' _).2 · trivial), fun i => link_mem.1 ((two _).1 (idem _) i)⟩, by simpa [sub_eq_add_neg] using congrArg Subtype.val q⟩
    lift a to V using fun r _ => a₁ r
    lift b to V using fun r _ => b₁ r
    have z : g' y = 0 := (smul_eq_zero_iff_right r0).1 (by rw [← map_smul, ← q, map_sub, idem, sub_self])
    obtain rfl : a + b = y := Subtype.ext s
    rw [map_add, (two b).2 fun i => link_mem.2 (b₂ i)] at z
    exact ⟨⟨a, (one _).2 a₂⟩, by simp [eq_neg_of_add_eq_zero_left z]⟩
  refine ⟨V.subtype ∘ₗ (1 - g) ∘ₗ p, V.subtype ∘ₗ (1 - g') ∘ₗ p, V.subtype ∘ₗ (1 - P.subtype ∘ₗ k ∘ₗ (1 - g')) ∘ₗ p, V.subtype ∘ₗ P.subtype ∘ₗ k ∘ₗ p, fun f m => ?_⟩
  lift f to V using fun r _ => m r
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, hp]
  let x : P := ⟨g f, (mP _).2 fun φ => hg f φ ▸ pr.1 _⟩
  let y := x - k ((1 - g') x)
  refine ⟨fun r => ⟨((1 - g) f).2 r trivial, ((1 - g') f).2 r trivial⟩, fun φ => by rw [LinearMap.sub_apply 1 π, ← hg]; exact (expand X u n (Word X u E.word) ∘ₗ φ.compLeft _).map_sub f.1 (g f).1,
    fun i => (map_sub ..).trans (congrArg _ (hg' f i)), Set.mem_of_eq_of_mem (y := y.1.1) (by simp [x, y]; abel)
      ⟨⟨(one _).1 y.2, fun i => link_mem.1 ((two _).1 (sub_eq_zero.1 ?_).symm i)⟩, fun r => by simpa using y.1.2 r trivial⟩⟩
  exact (((1 - g') ∘ₗ P.subtype).map_sub ..).trans (sub_eq_zero.2 (hk x).symm)

namespace Layout
variable {L : Layout S G} {w : List ℕ} {n d : ℕ} {Q : G.Value Λ}

variable (L) in
theorem link_forms {i f} (m : f ∈ L.ambient X (n :: w) d i) (r) : link X _ n r f ∈ L.forms₂ X d n i := by
  rw [link_apply, forms₂, degree_nat, degree_nat]; exact sum_mem fun p _ => tmul_mem (by simpa [whole] using m (p, r) trivial) (basis X _ n p).2

def opened (n : ℕ) (l : Cov (fun i => Word X (L.u i) w → X.A) (L.frame.mul (L.power w))) : Cov (fun i => Word X (L.u i) (n :: w) → A) (L.power (n :: w)) :=
  fun i u => l i u ∘ₗ expand X _ n _

def linked (n : ℕ) (l : Cov (fun _ => X.A ⊗[A] X.A) L.square.frame) (k : Cov (fun i => Word X (L.u i) w → A) (L.power w)) :
    Cov (fun i => Word X (L.u i) (n :: w) → X.A) (L.frame.mul (L.power (n :: w))) := fun i u => k i u.2.2 ∘ₗ .pi fun r => l i (u.1, u.2.1) ∘ₗ link X _ n r

theorem linked_box (l l' k) : linked (L := L) (X := X) (w := w) n (box l l') k = both (opened n (both k l')) l := funext₂ fun i u => LinearMap.ext fun f =>
  congrArg (k i u.2.2) (funext fun r => show dualDistrib A _ _ (l i u.1 ⊗ₜ l' i u.2.1) (link X _ n r f) = l' i u.2.1 (expand X _ n _ (l i u.1 ∘ f) r) by simp)

section
variable {F : ∀ i, Submodule A (Word X (L.u i) (n :: w) → X.A)} {x} (m : x ∈ (action Q (L.frame.mul (L.power (n :: w)))).span F)
include m

theorem sum_opened {P} (c : Fibre.Coords J (L.frame.mul (L.power w)).w P) (h : ∀ i, ∀ f ∈ F i, ∀ φ : Dual A X.A, expand X _ n _ (φ ∘ f) ∈ P i) (k l) :
    x (both (opened n k) l) = ∑ j, Q.op (L.frame.shift (G.mat _ (pair k (c.vec j)))) (x (both (opened n (c.cov j)) l)) := by
  refine (sum_of_span m (fun j i => Matrix.kronecker 1 (pair k (c.vec j) i)) (fun j => both (opened n (c.cov j)) l) _ fun i u f m => ?_).trans (sum_congr rfl fun j _ =>
    congrArg (Q.op · _) ((G.mat_kronecker L.frame _ 1 _).trans (by rw [map_one, mul_one])))
  refine .trans ?_ (congrArg (k i u.2) (c.sum i _ (h i f m (l i u.1))))
  rw [map_sum]; refine sum_congr rfl fun j _ => (Fintype.sum_prod_type _).trans ((Fintype.sum_eq_single u.1 fun v n => by simp [n.symm]).trans ?_)
  rw [map_sum]; exact sum_congr rfl fun v _ => by simp [mul_comm (c.cov j i v _)]; rfl

theorem sum_linked {P} (c : Fibre.Coords J L.square.frame.w P) (h : ∀ i, ∀ f ∈ F i, ∀ r, link X _ n r f ∈ P i) (l k) :
    x (linked n l k) = ∑ j, Q.op (G.mat _ (pair l (c.vec j))) (x (linked n (c.cov j) k)) := by
  refine (sum_of_span m (fun j i u v => pair l (c.vec j) i (u.1, u.2.1) (v.1, v.2.1) * (1 : Matrix _ _ A) u.2.2 v.2.2) _ _ fun i u f m => ?_).trans (sum_congr rfl fun j _ =>
    congrArg (Q.op · _) (G.mat_left L.square.frame (L.power w) _))
  refine .trans ?_ (congrArg (k i u.2.2) (show ∑ j, ∑ v, l i (u.1, u.2.1) (c.vec j i v) • (fun r => c.cov j i v (link X _ n r f)) = _ from funext fun r => by
    simpa [mul_comm, -link_apply] using congrArg (l i (u.1, u.2.1)) (c.sum i _ (h i f m r))))
  simp [Fintype.sum_prod_type, Matrix.one_apply, pair, linked, -link_apply]; rfl

end

set_option maxHeartbeats 800000 in
theorem meet_omega {E : Ord X} {s a} (pure : E.Pure s a) (un : ∀ i, ∃ n > 0, L.u i = n • s) (hn : a ≤ n) (hd : a ≤ d) (sE : ∀ i, E.Splits (L.u i) n) (sO : ∀ i, (E.omega n).Splits (L.u i) d)
    (sJ : ∀ i, ∃ π : End A _, LinearMap.IsProj (L.thick X d n i) π) {N} (wh : (L.sec X Q).Whole N) (le : N ≤ L.top X Q ⊤ d) :
    L.meet X (L.sec X Q).toValue (.pi .univ fun _ : Unit => L.top X _ N n ⊓ L.ideal X Q d n) n E = L.meet X Q (.pi .univ fun _ : Unit => N) d (E.omega n) := by
  have pE := L.isPiece_ord sE
  have pJ := L.square.isPiece_of (X.prod X) (Bounds.mono _ (L.adm_square X (Fibre.adm_forms L X d) (Fibre.adm_forms L X n)) fun _ => inf_le_left) sJ
  choose F π eF pF using sE; choose O _ eO pO using sO; choose ρ pρ using sJ
  simp only [eF] at pE
  obtain ⟨⟨_, ⟨cE⟩⟩, _, ⟨cJ⟩⟩ := And.intro pE.coords pJ.coords
  obtain ⟨⟨_, ⟨cd⟩⟩, _, ⟨cn⟩⟩ := And.intro (L.isPiece_whole X d).coords (L.isPiece_whole X n).coords
  obtain ⟨⟨_, ⟨D⟩⟩, _, ⟨D'⟩⟩ := And.intro (L.exists_word X E.word) (L.exists_word X (n :: E.word))
  have lO i : O i ≤ L.ambient X (n :: E.word) d i := fun _ m r _ => ((eO i).ge m).2 r
  have lF i : F i ≤ L.ambient X E.word n i := fun _ m r _ => ((eF i).ge m).2 r
  have onto (k : Cov (fun i => Word X (L.u i) (n :: E.word) → A) _) : opened (L := L) n (fun i u => k i u ∘ₗ collect X _ n _) = k := by ext : 2; exact LinearMap.ext (by simp [opened])
  rw [L.meet_map (fun _ m a => (m a trivial).1.2) eF (⟨_, pF ·⟩), L.meet_map (N := .pi .univ fun _ : Unit => N) (fun _ m a => (le (m a trivial)).2) eO (⟨_, pO ·⟩)]
  refine rlen_eq_of_injective_of_image_eq (M := Unit → Fun A (L.sec X Q) _ _) (M' := Unit → Fun A Q (L.frame.mul (L.power (n :: E.word))).w fun i => Word X (L.u i) (n :: E.word) → X.A)
    (P := Cov (fun i => Word X (L.u i) E.word → X.A) (L.frame.mul (L.power E.word)) × Cov (fun _ => X.A) L.frame → Q) 
    (.pi fun p => Q.eval p.2 ∘ₗ .proj (φ := fun _ => L.sec X Q) p.1 ∘ₗ .proj ()) 
    (.pi fun p => LinearMap.proj (φ := fun _ => Q) (both (opened (L := L) (X := X) (w := E.word) n p.1) p.2) ∘ₗ .proj ())
    (fun y _ z => funext₂ fun _ k => Tens.ext fun l => (congrFun z (k, l)).trans (map_zero _).symm) (fun x m z => funext fun _ =>
      (Fibre.Action.expand _ (times cd D') (Fibre.Action.span_mono _ lO (m.1 () trivial))).symm.trans (sum_eq_zero fun j _ =>
        (congrArg _ ((congrArg (x () <| both · (cd.cov j.1)) (onto (D'.cov j.2))).symm.trans (congrFun z (_, cd.cov j.1)))).trans (map_zero _))) (fun y ⟨m, sl⟩ => ?_) fun x ⟨m, sl⟩ => ?_ <;>
    (replace m := m () trivial; choose u mu eu using (Submodule.mem_iInf _).1 sl; replace eu k := congrFun (congrFun (eu k) ()); replace mu k := mu k () trivial)
  · have mem k : y () k ∈ N := Fibre.Action.expand _ (times cn D) (Fibre.Action.span_mono _ lF m) ▸
      Set.mem_of_eq_of_mem (Finset.sum_apply ..) (sum_mem fun j _ => wh _ _ (Set.mem_of_eq_of_mem (eu (D.cov j.2) (cn.cov j.1)).symm (Value.mem_sub.1 (mu _).1.1 _)))
    obtain ⟨x, mx, ex⟩ : ∃ x ∈ (action Q _).span (L.ambient X (n :: E.word) d), ∀ k l, x (both (opened n k) l) = Q.eval l (y () k) := by
      obtain ⟨v, hv, sum⟩ := sum_pure_eval (Λ := Λ) (L.isPiece_whole X d) cd
      refine ⟨_, sum_mem fun j (_ : j ∈ univ) => Fibre.Action.pure_mem _ ((times cd D').mem j) (Q.eval (cd.cov j.1) (y () fun i u => D'.cov j.2 i u ∘ₗ collect X _ n _)), fun k l => ?_⟩
      rw [sum_of_span m (pair (opened n k) <| D'.vec ·) (fun j i u => D'.cov j i u ∘ₗ collect X _ n _) k fun i u f m => by
        refine .trans ?_ ((congrArg (opened n k i u) (D'.sum i (collect X _ n _ f) trivial)).trans (congrArg (k i u) (expand_collect (f := f) (by simpa using ((eF i).ge m).2))))
        rw [map_sum]; exact sum_congr rfl fun _ _ => (sum_congr rfl fun _ _ => (mul_comm ..).trans ((opened n k i u).map_smul ..).symm).trans (map_sum ..).symm,
        Finset.sum_apply, Fintype.sum_prod_type_right, map_sum]
      refine sum_congr rfl fun j _ => .trans ?_ ((eval_op ..).trans (congrArg (Q.op _ <| Q.eval l ·) (sum Q _ ((L.top_nat X Q ⊤ d).le (le (mem _)) |>.2 |> (by simpa [whole] using ·))).symm)).symm
      simp only [map_sum, eval_pure, hv, ← End.mul_apply, ← map_mul, ← G.mat_kronecker]
      refine sum_congr rfl fun p _ => congrArg (fun m => Q.op (G.mat _ m) _) (funext₃ fun i a b => .trans ?_ ((opened n k i a.2).map_smul ..))
      exact congrArg (opened n k i a.2) (funext fun _ => by simp [times, pair, mul_comm])
    refine ⟨fun _ => x, ⟨fun _ _ => ?_, (Submodule.mem_iInf _).2 fun k => ⟨fun _ => y () _, fun _ _ => mem _, funext₂ fun _ l => (onto k ▸ ex _ l :).symm⟩⟩, funext fun _ => ex ..⟩
    choose g g' h h' H using fun i => have ⟨_, p, q⟩ := un i; pure.exists_maps p hn hd q (eF i) (pF i) (ρ := ρ i) (by simpa only [thick, forms₂, degree_nat] using! pρ i)
    replace H i f (m : f ∈ L.ambient X (n :: E.word) d i) := H i f fun r => by simpa [whole] using m r trivial
    have ext {g} (m : ∀ i, ∀ f ∈ L.ambient X (n :: E.word) d i, ∀ r, (g i : End A _) f r ∈ X.deg (d • e.unit (L.u i)))
        (z : ∀ k l' l, Fibre.push Λ g x (both (opened n (both k l')) l) = 0) : Fibre.push Λ g x = 0 := by
      replace m := Fibre.Action.push_mem _ (E' := L.ambient X (n :: E.word) d) (fun i f k r _ => by simpa [whole] using m i f k r) mx
      refine (Fibre.Action.expand _ (times cd D') m).symm.trans (sum_eq_zero fun j _ => (congrArg _ ?_).trans (map_zero _))
      change Fibre.push Λ g x (both (D'.cov j.2) _) = 0
      rw [← onto (D'.cov j.2)]
      exact (sum_opened m (times cn D) (fun _ _ _ _ _ _ => by simpa [whole] using sum_mem fun _ _ => Submodule.smul_mem _ _ (by simp)) _ (cd.cov j.1) :).trans
        (sum_eq_zero fun _ _ => (congrArg _ (z ..)).trans (map_zero _))
    have congr {k l} (q : ∀ i u, ∀ f ∈ L.ambient X (n :: E.word) d i, (k i u : Dual A _) f = (l i u : Dual A _) f) : x k = x l := by
      simpa using sum_of_span (J := Unit) mx 1 (fun _ => l) k fun i u f m => by simp [Matrix.one_apply, q i u f m]
    have z₁ := ext (g := g) (fun i f m r => ((H i f m).1 r).1) fun k l' l => (congr (l := both (opened n fun i u => both k l' i u ∘ₗ (1 - π i)) l) fun i u f m =>
      congrArg (both k l' i u.2) ((H i f m).2.1 _)).trans <| by
        rw [ex, sum_of_span (J := Empty) m nofun nofun _ fun i u f m => by simp [(pF i).2 f m]]; exact map_zero _
    have z₂ := ext (g := g') (fun i f m r => ((H i f m).1 r).2) fun k l' l => by
      obtain ⟨t, mt, r⟩ := (mu k).2
      obtain ⟨_, _, c, box⟩ := L.exists_square X d n
      obtain ⟨V, hV, sum⟩ := sum_pure_eval (Λ := Λ) (L.isPiece_square X d n) c
      rw [← linked_box]
      refine (congr (l := linked n (fun i u => Layout.box l l' i u ∘ₗ (1 - ρ i)) k) fun i u f m => congrArg (k i u.2.2) 
        (funext fun r => congrArg (Layout.box l l' i (u.1, u.2.1)) ((H i f m).2.2.1 r))).trans
        ((sum_linked mx c (fun i f m => L.link_forms m) ..).trans (.trans ?_ (mem_part.1 mt (fun i u => Layout.box l l' i u ∘ₗ (1 - ρ i)) fun i u f m => by simp [(pρ i).2 f m])))
      conv_rhs => rw [← sum Q t (thick_le mt), map_sum]
      refine sum_congr rfl fun j _ => ?_
      obtain ⟨a, b, q⟩ := box j
      rw [eval_pure, hV, q, linked_box, ex, ← r]; exact congrArg (Q.op _ <| Q.eval a ·) (eu k b).symm
    have := Fibre.Action.push_mem _ (f := fun i => .id - (h i ∘ₗ g i + h' i ∘ₗ g' i)) (E' := O) (fun i f m => (eO i).le (H i f m).2.2.2) mx
    have q := Fibre.Action.push_add _ (fun i => .id - (h i ∘ₗ g i + h' i ∘ₗ g' i)) ((fun i => h i ∘ₗ g i) + fun i => h' i ∘ₗ g' i) mx
    rw [Fibre.Action.push_add _ (fun i => h i ∘ₗ g i) _ mx, show Fibre.push Λ (fun i => h i ∘ₗ g i) x = 0 from congrArg (Fibre.push Λ h) z₁,
      show Fibre.push Λ (fun i => h' i ∘ₗ g' i) x = 0 from congrArg (Fibre.push Λ h') z₂, add_zero, add_zero] at q
    simp only [Pi.add_def, sub_add_cancel] at q
    exact (congrArg (· ∈ (action Q (L.frame.mul (L.power (n :: E.word)))).span O) q).mpr this
  have mem i f (m : f ∈ O i) := Ord.mem_omega.1 ((eO i).ge m).1
  refine ⟨fun _ k => u (opened n k) (), ⟨fun _ _ => ?_, (Submodule.mem_iInf _).2 fun k => ?_⟩, funext fun _ => eu ..⟩
  · refine Set.mem_of_eq_of_mem (funext fun k => Tens.ext fun l => ?_) (sum_mem fun j (_ : j ∈ univ) => Fibre.Action.pure_mem _ (cE.mem j) (u (opened n (cE.cov j)) ()))
    rw [Finset.sum_apply, map_sum]
    exact ((eu ..).trans (sum_opened m cE (fun i f m φ => (eF i).le ((mem i f m).1 φ)) k l)).trans (sum_congr rfl fun j _ => ((eval_op ..).trans (congrArg _ (eu ..))).symm)
  obtain ⟨V, hV, -⟩ := sum_pure_eval (Λ := Λ) pJ cJ
  obtain ⟨t, mt, et⟩ : ∃ t ∈ Q.part _ _ (L.thick X d n ·), ∀ l l', Q.eval (box l l') t = Q.eval l (u (opened n (both k l')) ()) :=
    ⟨∑ j, Q.pure (V j) (x () (linked n (cJ.cov j) k)), sum_mem fun j _ => (pure_mem (N := ⊤) (fun _ _ => id) trivial fun i u => Submodule.subset_span (hV j ▸ cJ.mem j i u)).2, fun l l' => by
      simp only [map_sum, eval_pure, hV]
      exact (sum_linked m cJ (fun i f m r => ⟨L.link_forms (fun r _ => ((eO i).ge m).2 r) r, (mem i f m).2 r⟩) ..).symm.trans (by rw [linked_box]; exact (eu ..).symm)⟩
  obtain ⟨-, y, my, r⟩ := exists_agrees (N := ⊤) (fun _ _ => id) (thick_le mt) fun _ _ => trivial
  have q l' : (L.sec X Q).eval l' y = u (opened n (both k l')) () := Tens.ext fun l => (r ..).trans (et ..)
  exact ⟨fun _ => y, fun _ _ => ⟨⟨Value.mem_sub.2 fun l => q l ▸ mu _, my.2⟩, t, mt, r⟩, funext₂ fun _ => q⟩

end Layout
end GaussianVarieties.Contract
