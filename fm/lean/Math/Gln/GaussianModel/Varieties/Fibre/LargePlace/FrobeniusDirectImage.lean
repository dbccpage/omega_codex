import Gln.GaussianModel.Varieties.Fibre.Value.FlatIdealProduct

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology
open scoped CategoryTheory

variable {A I K K' V V' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring K] [Algebra Qbar K] [Ring K'] [Algebra Qbar K']
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K' V'] {S : Blocks} {X : Variety A} [e : Embedded X S] {Z : Variety Qbar} [e' : Embedded Z S]
  {w : I → Type} [∀ i, Fintype (w i)] [∀ i, DecidableEq (w i)] {p : I → ℕ}

local notation "ρ" => Embedded.change e e'

theorem _root_.RamanujanBound.Variety.Rep.Hom.map_mem {M N : Z.Rep K} (u : M ⟶ N) {g m} (h : m ∈ M.deg g) : u m ∈ N.deg g := u.mod.map_mem h

structure Shows {N : Z.Rep K} (val : N →ₗ[K] V) (T : (S.ι → ℕ) → Set V) (Φ : X.A → V → V) : Prop where
  bij (v) : Set.BijOn val (N.deg (e'.unit v)) (T v)
  smul (f m) : val ((ρ).ring f • m) = Φ f (val m)

def Starts (N : Z.Rep K) : Prop := ∀ g, ∀ m ∈ N.deg g, m = 0 ∨ ∃ v, e'.unit v = g

@[elab_as_elim] theorem Starts.induction {N : Z.Rep K} (h : Starts N) {P : N → Prop} (m : N) (of : ∀ v, ∀ m ∈ N.deg (e'.unit v), P m) (add : ∀ m n, P m → P n → P (m + n)) : P m :=
  DirectSum.Decomposition.inductionOn N.deg (of 0 0 (zero_mem _)) (fun m => (h _ _ m.2).elim (· ▸ of 0 0 (zero_mem _)) fun ⟨v, z⟩ => of v _ (z ▸ m.2)) add m

theorem Shows.exists_hom {N : Z.Rep K} {N' : Z.Rep K'} {val : N →ₗ[K] V} {val' : N' →ₗ[K'] V'} {T T'} {Φ Φ' : X.A → _} (h : Shows val T Φ) (h' : Shows val' T' Φ') (low : Starts N)
    (φ : K →ₐ[Qbar] K') (t : V →ₛₗ[φ.toRingHom] V') (maps : ∀ v, Set.MapsTo t (T v) (T' v)) (comm : ∀ v, ∀ s ∈ T v, ∀ f, t (Φ f s) = Φ' f (t s)) :
    ∃ u : N.toMod ⟶ N'.toMod, (∀ (r : K) m, u (r • m) = φ r • u m) ∧ ∀ m, val' (u m) = t (val m) := by
  have (g) (m : N.deg g) : ∃ n : N'.deg g, val' n = t (val m) ∧ (m.1 = 0 → n = 0) := by
    by_cases z : m.1 = 0
    · exact ⟨0, by simp [z]⟩
    obtain ⟨v, rfl⟩ := (low g _ m.2).resolve_left z
    obtain ⟨n, k, eq⟩ := (h'.bij v).surjOn (maps v ((h.bij v).mapsTo m.2))
    exact ⟨⟨n, k⟩, eq, (z · |>.elim)⟩
  choose f eq zero using this
  let u := N.addOfParts fun g => .mk' (fun m => (f g m).1) fun m n => by
    obtain z | ⟨v, rfl⟩ := low g _ m.2
    · rw [zero g m z, show m = 0 from Subtype.ext z]; simp
    · exact (h'.bij v).injOn (f ..).2 (add_mem (f ..).2 (f ..).2) (by simp [eq])
  have mem {g m} (k : m ∈ N.deg g) : u m ∈ N'.deg g := Set.mem_of_eq_of_mem (Mod.addOfParts_apply _ k) (f g _).2
  have value (m) : val' (u m) = t (val m) := low.induction m (fun _ _ k => (congrArg val' (Mod.addOfParts_apply _ k)).trans (eq ..)) (by simp +contextual)
  have lin (r : K) (m) : u (r • m) = φ r • u m := low.induction m
    (fun v _ k => (h'.bij v).injOn (mem (N.act_mem r k)) (N'.act_mem _ (mem k)) (show val' (u (r • _)) = val' (φ r • _) by rw [value, val.map_smul, val'.map_smul, value]; exact t.map_smulₛₗ ..))
    (by simp +contextual)
  refine ⟨⟨⟨u.toAddHom, e'.surjective.forall.2 fun f => ?_⟩, mem⟩, lin, value⟩
  change ∀ m, u (_ • m) = e'.reduce f • u m
  induction f using MvPolynomial.induction_on with
  | C c => simpa using lin (algebraMap _ _ c)
  | add _ _ a b => simp [add_smul, a, b]
  | mul_X f x a =>
    intro m
    rw [map_mul, mul_smul, mul_smul, a]
    refine congrArg _ <| low.induction m (fun v m k => (h'.bij (Pi.single x.1 1 + v)).injOn ?_ ?_ ?_) (by simp +contextual)
    · exact mem (N.smul_mem' ((e'.system x.1).mem x.2) k (by rw [e'.unit_plus, e'.unit_single]))
    · exact N'.smul_mem' ((e'.system x.1).mem x.2) (mem k) (by rw [e'.unit_plus, e'.unit_single])
    · rw [show e'.reduce (.X x) = _ from (e.change_system e' x.1 x.2).symm, value, h.smul, h'.smul, value, comm v _ ((h.bij v).mapsTo k)]

theorem Shows.exists_map {N N' : Z.Rep K} [Module K V'] {val : N →ₗ[K] V} {val' : N' →ₗ[K] V'} {T T'} {Φ Φ' : X.A → _} (h : Shows val T Φ) (h' : Shows val' T' Φ') (low : Starts N)
    (t : V →ₗ[K] V') (maps : ∀ v, Set.MapsTo t (T v) (T' v)) (comm : ∀ v, ∀ s ∈ T v, ∀ f, t (Φ f s) = Φ' f (t s)) : ∃ u : N ⟶ N', ∀ m, val' (u m) = t (val m) :=
  have ⟨u, l, z⟩ := h.exists_hom h' low (.id ..) t maps comm; ⟨⟨u, l⟩, z⟩

theorem Shows.like {N N' : Z.Rep K} [Module K V'] {val : N →ₗ[K] V} {val' : N' →ₗ[K] V'} {T T'} {Φ Φ' : X.A → _} (h : Shows val T Φ) (h' : Shows val' T' Φ') (low : Starts N)
    (t : V →ₗ[K] V') (bij : ∀ v, Set.BijOn t (T v) (T' v)) (comm : ∀ v, ∀ s ∈ T v, ∀ f, t (Φ f s) = Φ' f (t s)) : N.Like N' := by
  obtain ⟨u, eq⟩ := h.exists_map h' low t (bij · |>.mapsTo) comm
  refine Rep.like_of_isoOn u <| .mk (Mod.injOn_of_deg u.mod fun x _ g m k z => ⟨1, x.ideal.one_notMem, (one_smul ..).trans <| (low g m k).elim id ?_⟩) (e'.surjOn_of_cone (g := 0) u.mod ?_)
  · rintro ⟨v, rfl⟩; exact ((bij v).comp (h.bij v)).injOn k (zero_mem _) (by simpa [eq] using congr(val' $z))
  · simp only [sub_zero, e'.mem_cone]
    rintro _ ⟨v, rfl⟩ n k
    exact (((bij v).comp (h.bij v)).surjOn ((h'.bij v).mapsTo k)).imp fun m z => (h'.bij v).injOn (u.map_mem z.1) k ((eq m).trans z.2)

variable (Z) in
theorem exists_extension {B : Type} [Ring B] [Algebra Qbar B] (ψ : X.A →+* B) (h : ∀ a, ψ (algebraMap A _ a) = algebraMap Qbar B (algebraMap A _ a)) :
    ∃ φ : Z.A →ₐ[Qbar] B, ∀ f, φ ((ρ).ring f) = ψ f := by
  obtain ⟨φ, gen⟩ : ∃ φ : S.Poly Qbar →ₐ[Qbar] B, ∀ x, φ (.X x) = ψ (e.reduce (.X x)) :=
    let t : Multiplicative (S.Var →₀ ℕ) →* B := ψ.toMonoidHom.comp (e.reduce.toRingHom.toMonoidHom.comp (AddMonoidAlgebra.of A _))
    ⟨AddMonoidAlgebra.lift Qbar _ _ t, fun x => (AddMonoidAlgebra.lift_single t (.single x 1) 1).trans (one_smul ..)⟩
  have eq (f : S.Poly A) : φ (f.map (algebraMap A _)) = ψ (e.reduce f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [h]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ x a => simp only [map_mul, a, MvPolynomial.map_X, gen]
  have le : S.ideal Qbar ≤ RingHom.ker φ := (Blocks.map_ideal (A := A)).ge.trans (Ideal.map_le_iff_le_comap.2 fun f m => (eq f).trans (by simp [e.reduce_eq_zero.2 m]))
  obtain ⟨t, val⟩ : ∃ t : Z.A →+* B, ∀ f, t (e'.reduce f) = φ f :=
    ⟨_, e'.reduce.toRingHom.liftOfRightInverse_comp_apply _ (rightInverse_surjInv e'.surjective) ⟨φ.toRingHom, fun _ m => le (e'.reduce_eq_zero.1 m)⟩⟩
  exact ⟨⟨t, fun c => by simpa using val (.C c)⟩, e.surjective.forall.2 (by simp [eq, val])⟩

theorem exists_rep [Module Qbar V] [IsScalarTower Qbar K V] (φ : Z.A →ₐ[Qbar] End K V) (W : Z.G → Submodule K V) (mem : ∀ {g h a s}, a ∈ Z.deg g → s ∈ W h → φ a s ∈ W (g + h)) :
    ∃ (N : Z.Rep K) (val : N →ₗ[K] V), (∀ g, Set.BijOn val (N.deg g) (W g)) ∧ ∀ a m, val (a • m) = φ a (val m) := by
  suffices ∃ (N : Z.Rep K) (val : N →+ V), (∀ r m, val (N.act r m) = r • val m) ∧ (∀ g, Set.BijOn val (N.deg g) (W g)) ∧ ∀ a m, val (a • m) = φ a (val m) from
    have ⟨N, val, l, h⟩ := this; ⟨N, ⟨val.toAddHom, l⟩, h⟩
  obtain ⟨P, eq⟩ : ∃ P : Z.Parts (W ·), ∀ g h (a : Z.deg g) (s : W h), (P.act rfl a s).1 = φ a s :=
    ⟨⟨fun z => .mk₂ _ (fun a s => ⟨φ a s, z ▸ mem a.2 s.2⟩) (by simp) (by simp) (by simp) (by simp), by simp, by simp⟩, fun _ _ _ _ => rfl⟩
  choose act acts using fun r : K => show ∃ u : Mod.ofParts P ⟶ .ofParts P, ∀ g s, u (P.of g s) = P.of g (r • s) from
    ⟨P.map P (fun _ => DistribSMul.toAddMonoidHom _ r) fun _ _ a s => Subtype.ext (by simp [eq]), fun _ _ => P.map_of ..⟩
  have ext {f g : End Z.A (Mod.ofParts P)} (z : ∀ h s, f (P.of h s) = g (P.of h s)) : f = g := LinearMap.ext (P.induction z fun _ _ a b => by rw [map_add, map_add, a, b])
  obtain ⟨val, of⟩ : ∃ val : P.Total →+ V, ∀ g s, val (P.of g s) = s.1 := ⟨(DirectSum.coeAddMonoidHom W :), DirectSum.coeAddMonoidHom_of W⟩
  refine ⟨⟨.ofParts P, .ofLinearMap ⟨⟨fun r => (act r).hom, fun _ _ => ext (by simp [acts, add_smul])⟩, fun _ _ => ext (by simp [acts])⟩ (ext (by simp [acts]))
    fun _ _ => ext (by simp [acts, mul_smul]), fun r _ _ => (act r).map_mem⟩, val,
    fun r => P.induction (C := fun m => val (act r m) = r • val m) (by simp [acts, of]) fun _ _ a b => by rw [map_add, map_add, map_add, a, b, smul_add],
    fun g => ⟨?_, ?_, fun s m => ⟨_, P.of_mem ⟨s, m⟩, of ..⟩⟩, fun a => P.induction (C := fun m => val (a • m) = φ a (val m)) (fun g s => ?_) (by simp +contextual)⟩
  · rintro _ ⟨s, rfl⟩; exact Set.mem_of_eq_of_mem (of _ s) s.2
  · rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ z; exact congrArg _ (Subtype.ext (by rwa [← of, ← of]))
  · exact DirectSum.Decomposition.inductionOn (motive := fun a => val (a • P.of g s) = φ a (val (P.of g s))) Z.deg (by simp)
      (fun a => by rw [P.smul_of rfl a.2, of, of, eq]) (by simp +contextual [add_smul]) a

variable (θ : Action A K K w) {E F G : I → X.Mod}

variable (p) in
structure Action.HasLargeCharacteristic : Prop where
  prime (i) : (p i).Prime
  fermat (i) (a : A) : (p i : A) ∣ a ^ p i - a
  kills : θ.Kills (p ·)
  scalar (a : A) (q) : θ.op (fun _ => a • 1) q = algebraMap A Qbar a • q
  pos (i) : 0 < Fintype.card (w i)

variable (K E) in
def mul (f : I → X.A) : End K (Fun A K w (E ·)) := push K fun i => Algebra.lsmul A A (E i) (f i)

variable (p E) in
abbrev Realises {N : Z.Rep K} (val : N →ₗ[K] Fun A K w (E ·)) : Prop :=
  Shows val (fun v => θ.span fun i => (E i).deg (p i • e.unit v)) fun f : X.A => mul K E (f ^ p ·)

variable {θ}

theorem Action.Kills.push {P P' : I → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] [∀ i, AddCommGroup (P' i)] [∀ i, Module A (P' i)] {c} (h : θ.Kills c)
    {f g : ∀ i, P i →ₗ[A] P' i} {W s} (m : s ∈ θ.span W) (z : ∀ i, ∀ x ∈ W i, ∃ y, f i x = g i x + c i • y) : push K f s = push K g s := by
  rw [← sub_add_cancel f g, θ.push_add _ _ m, add_eq_right]
  exact θ.span_bot.le (h.span_le (.of_forall fun i => Set.forall_mem_image.2 fun x k => have ⟨y, z⟩ := z i x k; ⟨-y, by simp [z]⟩) ((θ.map_span (f - g)).le ⟨s, m, rfl⟩))

theorem mul_mem {f : I → X.A} {a b c : I → X.G} {s} (h : ∀ i, f i ∈ X.deg (a i)) (m : s ∈ θ.span fun i => (E i).deg (b i)) (z : ∀ i, a i + b i = c i) :
    mul K E f s ∈ θ.span fun i => (E i).deg (c i) := θ.push_mem (fun i _ m => (E i).smul_mem' (h i) m (z i)) m

variable (Z E) in
theorem Action.HasLargeCharacteristic.exists_act (H : θ.HasLargeCharacteristic p) : ∃ φ : Z.A →ₐ[Qbar] End K (θ.span fun i => (⊤ : Submodule A (E i))), ∀ f s, φ ((ρ).ring f) s = mul K E (f ^ p ·) s.1 := by
  set C := θ.span fun i => (⊤ : Submodule A (E i))
  have scalar (a : A) (s : C) : mul K E (algebraMap A _ a ^ p ·) s.1 = algebraMap A Qbar a • s.1 := by
    refine (H.kills.push (g := fun _ => a • .id) s.2 fun i x _ => ?_).trans <| LinearMap.mem_eqLocus.1 <|
      θ.span_le (N := LinearMap.eqLocus (push K fun i => a • .id (M := E i)) (algebraMap A Qbar a • LinearMap.id)) (fun v _ q => ?_) s.2
    · obtain ⟨b, z⟩ := H.fermat i a
      refine ⟨b • x, show algebraMap A X.A a ^ p i • x = _ from ?_⟩
      rw [← map_pow, algebraMap_smul, sub_eq_iff_eq_add'.1 z, add_smul, mul_smul]; rfl
    · simpa [H.scalar, Matrix.one_apply, θ.push_pure] using (θ.pure_op v (fun _ => a • 1) q).symm
  obtain ⟨ψ, val⟩ : ∃ ψ : X.A →+* End K C, ∀ f s, ψ f s = mul K E (f ^ p ·) s.1 := by
    obtain ⟨ψ, val⟩ : ∃ ψ : X.A → End K C, ∀ f s, ψ f s = mul K E (f ^ p ·) s.1 :=
      ⟨fun f => (mul K E (f ^ p ·)).restrict (p := C) (q := C) fun _ => θ.push_mem fun _ _ _ => trivial, fun _ _ => rfl⟩
    refine ⟨.mk' ⟨⟨ψ, ?_⟩, fun f g => ?_⟩ fun f g => ?_, val⟩ <;> refine LinearMap.ext fun s => Subtype.ext ((val ..).trans ?_)
    · exact θ.push_congr (g := fun _ => .id) s.2 (by simp)
    · refine .trans ?_ ((val f _).trans (congrArg _ (val g s))).symm
      exact θ.push_congr (g := fun i => Algebra.lsmul A A (E i) (f ^ p i) ∘ₗ Algebra.lsmul A A (E i) (g ^ p i)) s.2 (by simp [mul_pow])
    · refine ((H.kills.push s.2 fun i x _ => ?_).trans (θ.push_add _ _ s.2)).trans (congrArg₂ (· + ·) (val f s) (val g s)).symm
      obtain ⟨r, z⟩ := exists_add_pow_prime_eq (H.prime i) f g
      exact ⟨(f * g * r) • x, by simp [z, mul_smul, Nat.cast_smul_eq_nsmul, -map_pow]⟩
  obtain ⟨φ, eq⟩ := exists_extension (X := X) (B := End K C) Z ψ fun a => by
    refine LinearMap.ext fun s => Subtype.ext ?_; rw [val, scalar]; rfl
  exact ⟨φ, fun f => eq f ▸ val f⟩

variable (Z E) in
theorem Action.HasLargeCharacteristic.exists_sheaf (H : θ.HasLargeCharacteristic p) : ∃ N : Z.Rep K, Starts N ∧ ∃ val : N →ₗ[K] _, Realises p θ E val := by
  classical
  obtain ⟨φ, eq⟩ := H.exists_act Z E
  let C := θ.span fun i => (⊤ : Submodule A (E i))
  let W : Z.G → Submodule K C := extend e'.unit (fun v => (θ.span fun i => (E i).deg (p i • e.unit v)).comap C.subtype) ⊥
  have unit (v) : W (e'.unit v) = _ := e'.unit_injective.extend_apply ..
  have low {g s} (m : s ∈ W g) : s = 0 ∨ ∃ v, e'.unit v = g := or_iff_not_imp_right.2 fun n => (extend_apply' _ _ _ n : W g = _).le m
  have mem {g a} (m : a ∈ Z.deg g) : ∀ h, ∀ s ∈ W h, φ a s ∈ W (g + h) := by
    refine e'.form_induction (C := fun g a => ∀ h, ∀ s ∈ W h, φ a s ∈ W (g + h)) (fun c h s m => by simpa using (W h).smul_of_tower_mem c m) (by simp)
      (fun _ _ _ a b h s m => by simpa using add_mem (a h s m) (b h s m)) (fun g i j a _ ih h s m => ?_) m
    obtain rfl | ⟨v, rfl⟩ := low m
    · simp
    rw [map_mul, add_assoc, ← e'.unit_single, ← e'.unit_plus, ← e.change_system e']
    refine ih _ _ ((unit _).ge (show (φ _ s).1 ∈ θ.span _ from ?_))
    rw [eq]
    exact mul_mem (X.pow_mem ((e.system i).mem j) <| p ·) ((unit v).le m) fun _ => by rw [e.unit_plus, e.unit_single, smul_add]
  obtain ⟨N, val, bij, smul⟩ := exists_rep φ W fun m => mem m _ _
  refine ⟨N, fun g m k => (low ((bij g).mapsTo k)).imp_left fun z => (bij g).injOn k (zero_mem _) (z.trans val.map_zero.symm), C.subtype ∘ₗ val,
    fun v => .comp (g := Subtype.val) ?_ (bij _), fun f m => (congrArg Subtype.val (smul _ m)).trans (eq f (val m))⟩
  rw [unit]
  exact ⟨fun _ => id, Subtype.val_injective.injOn, fun s m => ⟨⟨s, θ.span_mono (fun _ => le_top) m⟩, m, rfl⟩⟩

end GaussianVarieties.Fibre
