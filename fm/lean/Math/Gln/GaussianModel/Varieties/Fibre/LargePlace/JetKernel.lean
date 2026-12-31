import Gln.GaussianModel.Varieties.Fibre.LargePlace.ExactDirectImage

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianVarieties.Fibre
open Filter Module RamanujanBound RamanujanBound.Variety Function Finset GaussianCohomology GaussianFoundations.Laurent Jets
open CategoryTheory hiding Mod

variable {A I : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] {S T : Blocks} {X Y : Variety A} [e : Embedded X S] [base : Base X] [f : Embedded Y T]

section
variable {E : Y.Mod} {u : S.ι → ℕ} {a b : ℕ}

def AnnihilatesPositiveDegrees (E : Y.Mod) (x : Y.A) : Prop := ∀ g ∈ f.cone, ∀ m ∈ E.deg g, x • m = 0

theorem AnnihilatesPositiveDegrees.push {x} (φ : Map Y X) (h : AnnihilatesPositiveDegrees E (φ.ring x)) (inj : Injective φ.deg) (pos : ∀ g ∈ e.cone, φ.deg g ∈ f.cone) : AnnihilatesPositiveDegrees (φ.push E) x := fun g c _ m =>
  φ.fromPush_injective E inj (by rw [LinearMap.map_smulₛₗ, map_zero]; exact h _ (pos g c) _ (φ.fromPush_mem m))

theorem smul_mem_torsion (E : Y.Mod) {g x} (k : x ∈ Y.deg g) (h : ∀ (z : Y.Point) (m : E), ∃ s ∉ z.ideal, s • x • m = 0) (m : E) : x • m ∈ Y.torsion E :=
  Mod.apply_mem_torsion (E.mul ⟨g, x, k⟩) h m

theorem AnnihilatesPositiveDegrees.thicken {x n} (h : AnnihilatesPositiveDegrees E (x ^ n)) (φ : Map Y X) [φ.Linear] {g d y} (nice : Nice (((thicken φ (e.thick u)).obj E).twist g)) (hy : y ∈ (X.prod Y).deg d)
    (cone : d ∈ (Embedded.prod (e := e) (e' := f)).cone)    (near : ∀ j, ∃ v, (X.snd Y).ring (φ.ring (mon e j v)) * y ∈ .span {(X.snd Y).ring x} ⊔ (⨆ i, e.diag i).map (cross φ).ring) :
    AnnihilatesPositiveDegrees (((thicken φ (e.thick u)).obj E).twist g) (y ^ (n + (∑ i, u i + 1))) := fun _ c ξ m => by
  let N := (Jets.thicken φ (e.thick u)).obj E
  suffices y ^ (n + (∑ i, u i + 1)) • ξ ∈ (X.prod Y).torsion N from (nice.at (add_mem (nsmul_mem cone _) c)).eq_zero (Mod.smul_mem _ ((X.prod Y).pow_mem hy _) m) this
  refine smul_mem_torsion N ((X.prod Y).pow_mem hy _) (fun z ξ => ?_) ξ
  have one : ∃ s ∉ z.ideal, s • (X.snd Y).ring x ^ n • ξ = 0 := by
    have add (ξ η : N) : (∃ s ∉ z.ideal, s • (X.snd Y).ring x ^ n • ξ = 0) → (∃ s ∉ z.ideal, s • (X.snd Y).ring x ^ n • η = 0) → ∃ s ∉ z.ideal, s • (X.snd Y).ring x ^ n • (ξ + η) = 0 :=
      fun ⟨s, p, a⟩ ⟨t, q, b⟩ => ⟨_, z.isPrime.mul_notMem p q, by rw [smul_add, smul_add, mul_smul, mul_smul, b, smul_comm s, a]; simp⟩
    let := N.internal.chooseDecomposition
    refine DirectSum.Decomposition.inductionOn (motive := fun ξ : N => ∃ s ∉ z.ideal, s • (X.snd Y).ring x ^ n • ξ = 0) N.deg ⟨1, z.ideal.one_notMem, by simp⟩
      (fun ξ => thicken_induction ξ.2 (fun r _ m k => ?_) add) add ξ
    generalize (_ : X.G × Y.G).2 = d at k
    obtain ⟨s, ns, c⟩ := f.exists_cone ((X.snd Y).pt z) d 0
    rw [sub_zero] at c
    refine ⟨_, ((X.snd Y).mem_pt s.mem).not.1 ns, ?_⟩
    have := congr((X.fst Y).ring r • toThickening₂ E φ (e.thick u) $(h _ c _ (E.smul_mem s.mem k)))
    simp only [LinearMap.map_smulₛₗ, map_pow, map_zero, smul_zero, smul_smul] at this ⊢
    convert this using 2; rw [map_mul, map_pow]; ring
  choose j nj using fun i => not_forall.1 (not_exists.1 (mt e.irr_le_iff.2 ((φ.comp (X.snd Y)).pt z).relevant) i)
  obtain ⟨⟨s, ns, one⟩, v, mem⟩ := one, near j
  replace mem := Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow mem (n + (∑ i, u i + 1)))
  rw [Ideal.span_singleton_pow, ← Ideal.map_pow, Ideal.mem_span_singleton_sup] at mem
  obtain ⟨r, t, mem, eq⟩ := mem
  have two : t • ξ = 0 := ξ.inductionOn fun _ => (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul
    (Ideal.map_mono (by simpa only [sup_univ_eq_iSup] using! pow_iSup_le univ e.diag u) mem) trivial)
  refine ⟨s * _, z.isPrime.mul_notMem ns (mt (z.isPrime.mem_of_pow_mem (r := (X.snd Y).ring (φ.ring (mon e j v))) (n + (∑ i, u i + 1))) ?_), show _ • y ^ _ • ξ = 0 from ?_⟩
  · simp only [mon, map_prod, map_pow]
    exact prod_pow_notMem (fun i => ((φ.comp (X.snd Y)).mem_pt ((e.system i).mem _)).not.1 (nj i)) v
  · rw [mul_smul, smul_smul _ (y ^ _), ← mul_pow, ← eq, add_smul, two, add_zero, mul_smul, smul_comm s, one, smul_zero]

variable (X u a b) in
abbrev liftOf : (X.prod X).Mod ⥤ (X.prod (X.prod X)).Mod :=
  thicken (X.fst X) (e.thick u) ⋙ Mod.twistFunctor (X := X.prod (X.prod X)) (a • e.unit u, b • e.unit u, a • e.unit u)

variable (X a) in
structure TwistLargeForKernels : Prop extends Roomy X a where
  lift {u : S.ι → ℕ} {b} : (∀ i, 0 < u i) → a ≤ b → Gentle (liftOf X u a b)

variable (X) in
theorem eventually_twistLargeForKernels : ∀ᶠ a in atTop, TwistLargeForKernels X a := by
  obtain ⟨c, d, h⟩ := gentle_thicken (X.fst X) fun _ h => e.mem_cone_prod.2 ⟨h, zero_mem _⟩
  filter_upwards [eventually_roomy X, eventually_room (X := X) c, eventually_room (X := X) (d ∘ .inl), eventually_room (X := X) (d ∘ .inr)] with a r x y z
  exact ⟨r, fun p l => h _ _ _ (x a le_rfl _ p) (e.mem_cone_prod.2 ⟨y _ l _ p, Set.mem_of_eq_of_mem ((sub_zero _).trans (sub_add_cancel ..).symm) (add_mem (z a le_rfl _ p) (e.unit_mem_cone _))⟩)⟩

theorem exists_column {K : (X.prod X).Mod} {h : X.G} (nice : Nice (((thicken (.id X) (e.thick u)).obj (col K (h + a • e.unit u))).twist (a • e.unit u, b • e.unit u))) :
    ∃ f : (jetOf X u a b).obj (col K (h + a • e.unit u)) ⟶ col ((outer X X).push ((liftOf X u a b).obj K)) h, X.IsoOn .univ f.hom := by
  set C := col K (h + a • e.unit u)
  set M := ((thicken (.id X) (e.thick u)).obj C).twist (a • e.unit u, b • e.unit u)
  set N := (liftOf X u a b).obj K
  let ι := (X.fst X).fromPush (K.twist (0, h + a • e.unit u))
  have inj (N) := (X.fst X).fromPush_injective N fun _ _ => congrArg Prod.fst
  obtain ⟨t, val⟩ : ∃ t : M →ₛₗ[(cross (X.fst X)).ring] N, ∀ m, t (toThickening₂ C _ _ m) = toThickening₂ K _ _ (ι m) := by
    let := Module.compHom N (cross (X.fst X)).ring
    let v := (X.snd X).descLin (M := C) (T := N) ⟨⟨(toThickening₂ K _ _ <| ι ·), by simp⟩, fun x m =>
      (congrArg _ (ι.map_smulₛₗ x m)).trans ((LinearMap.map_smulₛₗ ..).trans (congrArg (· • toThickening₂ K (X.fst X) (e.thick u) (ι m)) (cross_snd _ x).symm))⟩
    let t := Submodule.liftQ ((e.thick u).map (cross (.id X)).ring • ⊤) v <| Submodule.smul_le.2 fun r m ξ _ => (v.map_smul r ξ).trans <|
      Quotient.inductionOn (motive := fun n : N => r • n = 0) (v ξ) fun _ => (Submodule.Quotient.mk_eq_zero _).2 <|
        Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ (by rwa [cross_id, Ideal.map_id] at m)) trivial
    exact ⟨⟨t.toAddHom, t.map_smul⟩, fun m => show v ((X.snd X).toPull C m) = _ from (X.snd X).descLin_toPull ..⟩
  replace val (x m) : t ((X.fst X).ring x • toThickening₂ C _ _ m) = (X.fst (X.prod X)).ring x • toThickening₂ K (X.fst X) (e.thick u) (ι m) := by rw [t.map_smulₛₗ, val, pair_fst]
  have mem {g : X.G} {ξ} (m : ξ ∈ M.deg (g, 0)) : t ξ ∈ N.deg (g, 0, h) := thicken_induction (C := (t · ∈ _)) m (fun x k m l => by
    rw [val]
    exact Mod.smul_mem' ((thicken (X.fst X) (e.thick u)).obj K) ((X.fst _).map_mem k)
      ⟨_, (X.snd _).toPull_mem (M := K) (m := ι m) ((X.fst X).fromPush_mem (N := K.twist (0, h + a • e.unit u)) l), rfl⟩
      (Prod.ext (add_zero _) (Prod.ext ((zero_add _).trans (add_zero _)) (show 0 + (0 + (h + a • e.unit u)) = h + a • e.unit u by abel)))) fun _ _ a b => Set.mem_of_eq_of_mem (t.map_add ..) (add_mem a b)
  let j : col ((outer X X).push N) h ≅ (X.fst (X.prod X)).push (N.twist (0, 0, h)) := pushIso _ _ _ _ ((outer X X).fromPush N).toAddMonoidHom
    (fun x ξ => (((outer X X).fromPush N).map_smulₛₗ _ ξ).trans (congrArg (· • _) (pair_fst ..))) fun g => by
      convert! (outer X X).bijOn_fromPush N ((X.fst X).deg g + (0, h)) using 1
      rw [outer_deg]; exact congrArg (fun d => SetLike.coe (N.deg d)) (Prod.ext rfl (Prod.ext (add_zero _) rfl))
  obtain ⟨f, eq⟩ := (X.fst (X.prod X)).exists_pushLift (N.twist (0, 0, h)) ((X.fst X).push M) ⟨⟨(t <| (X.fst X).fromPush M ·), by simp⟩, fun x m => by
    dsimp only; rw [LinearMap.map_smulₛₗ, t.map_smulₛₗ, pair_fst]⟩ fun g _ m =>
      N.mem_of_eq (mem ((X.fst X).fromPush_mem m)) (Prod.ext (add_zero g).symm (zero_add ((0, h) : X.G × X.G)).symm)
  refine ⟨f ≫ j.inv, .comp (.of_bijective (Mod.equiv j.symm).bijective) (.mk (Mod.injOn_of_deg f fun x _ g m k z => ?_) (e.surjOn_of_cone (g := 0) f fun g _ m k => ?_))⟩
  · obtain ⟨s, ns, c⟩ := e.exists_cone x g 0
    refine ⟨_, ns, inj M (.trans ?_ (map_zero _).symm)⟩
    replace k := (X.fst X).fromPush_mem (Mod.smul_mem _ s.mem k)
    replace z : t ((X.fst X).fromPush M (s.val • m)) = 0 := (eq _).symm.trans (by rw [f.hom.map_smul, z, smul_zero, map_zero])
    generalize (X.fst X).fromPush M (s.val • m) = ξ at k z ⊢
    refine (nice.at (e.mem_cone_prod.2 ⟨show s.deg + g ∈ e.cone by simpa using c, zero_mem _⟩)).eq_zero k (one_smul (X.prod X).A ξ ▸ Mod.apply_mem_torsion (Mod.ofElement M k) (fun y c => ?_) 1)
    obtain ⟨_, _, _, F, r, hr, n⟩ := exists_local_frame (.id X) u y (s.deg + g + a • e.unit u)
    have k := Mod.smul_mem' ((thicken (.id X) (e.thick u)).obj C) ((X.fst X).map_mem hr) k (l := (_, _)) (Prod.ext (sub_add_cancel ..) rfl)
    refine ⟨_, n, (smul_comm _ (c : (X.prod X).A) ξ).trans (smul_eq_zero_of_right _ ((mul_smul ..).trans ((F.expand k).symm.trans (sum_eq_zero fun i _ => ?_))))⟩
    have := thicken_induction (C := fun ξ => ι (F.eval C (.id X) i ξ) = F.eval K (X.fst X) i (t ξ)) k
      (fun _ _ _ _ => by rw [val, F.eval_fst, F.eval_fst]; exact ι.map_smulₛₗ ..) fun _ _ a b => by rw [t.map_add, map_add, map_add, map_add, a, b]
    rw [t.map_smulₛₗ, z, smul_zero, map_zero] at this
    rw [inj _ (this.trans ι.map_zero.symm), map_zero, smul_zero]
  · suffices ∃ n, t ((X.fst X).fromPush M n) = _ from this.imp fun n z => (X.fst _).fromPush_injective _ (fun _ _ => congrArg Prod.fst) ((eq n).trans z)
    refine thicken_induction (C := fun ξ => ∃ n, t ((X.fst X).fromPush M n) = ξ) ((X.fst _).fromPush_mem k) (fun x k m l => ?_)
      fun _ _ ⟨m, p⟩ ⟨n, q⟩ => ⟨m + n, by rw [map_add, map_add, p, q]⟩
    obtain ⟨n, hn, rfl⟩ := ((X.fst X).bijOn_fromPush (K.twist (0, h + a • e.unit u)) (b • e.unit u)).surjOn
      (K.mem_of_eq l (Prod.ext (show 0 + 0 + b • e.unit u = b • e.unit u + 0 by abel) (add_assoc 0 h _)))
    exact (((X.fst X).bijOn_fromPush M g).surjOn (Mod.smul_mem' ((thicken (.id X) (e.thick u)).obj C) ((X.fst X).map_mem k) ⟨_, (X.snd X).toPull_mem hn, rfl⟩
      (Prod.ext (show g + 0 + a • e.unit u + 0 = g + a • e.unit u by abel) rfl))).imp fun _ z => (congrArg t z.2).trans (val x n)

end

variable {p : I → ℕ} {u : I → S.ι → ℕ} {W : I → ℝ} {a : ℕ}

variable (p u) in
structure Scaled : Prop where
  pos (i k) : 0 < u i k
  le (i k) : p i ≤ u i k
  ge : ∃ c : ℕ, ∀ i k, u i k ≤ c * p i

variable (X) in
theorem Scaled.slow (h : Scaled p u) : Slow p (e.unit <| u ·) := h.ge.imp fun _ l i => ⟨_, rfl, l i⟩

theorem slow_zero : Slow p fun _ => (0 : X.G) := ⟨0, fun _ => ⟨0, by simp⟩⟩

theorem Slow.pair {g : I → X.G} {h : I → Y.G} : Slow p g → Slow p h → Slow (X := X.prod Y) p fun i => (g i, h i) := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, fun i =>
  have ⟨v, x, l⟩ := a i; have ⟨w, y, m⟩ := b i
  ⟨Sum.elim v w, Prod.ext x y, add_mul c d _ ▸ Sum.rec (le_add_right <| l ·) (le_add_left <| m ·)⟩⟩

theorem Big.thicken {E : I → Y.Mod} (b : Big p W E) (s : Scaled p u) (φ : Map Y X) [φ.Linear] {g h} (x : Slow (X := X) p g) (y : Slow (X := Y) p h)
    (nice : ∀ i, Nice (((thicken φ (e.thick (u i))).obj (E i)).twist (g i, h i))) :
    Big p (fun i => W i * S.vol (u i ·)) fun i => ((Jets.thicken φ (e.thick (u i))).obj (E i)).twist (g i, h i) := ⟨nice, fun c => by
  obtain ⟨⟨C, right⟩, d, x⟩ := (b.twist y).le c, x
  obtain ⟨D, left⟩ := exists_basis X (c + d)
  refine ⟨D * C, fun i v l => ?_⟩
  obtain ⟨w, z, k⟩ := x i
  obtain ⟨β, B, left⟩ := left _ (s.pos i) (fun j => (v (.inl j) + w j : ℕ)) fun j =>
    mod_cast (add_le_add (l _) (k j)).trans ((add_mul ..).ge.trans (Nat.mul_le_mul_left _ (s.le i j)))
  replace B : Basis β A (X.deg (e.unit (v ∘ .inl) + g i)) := by rw [← z, ← e.unit_plus]; exact B
  have ⟨_, _⟩ := ((b.twist y).nice i).free (f.unit_mem_cone (v ∘ .inr))
  let N := (Jets.thicken φ (e.thick (u i))).obj (E i)
  let B' := finBasis A (((E i).twist (h i)).deg (f.unit (v ∘ .inr)))
  let t (j : β × Fin _) : N := (X.fst Y).ring (B j.1) • toThickening₂ (E i) φ _ (B' j.2)
  have := Module.Finite.span_of_finite A (Set.finite_range t)
  refine le_trans (Nat.cast_le.2 (((Submodule.finrank_mono (t := .span A (.range t)) ?_)).trans (finrank_range_le_card t))) ?_ <;> try assumption
  · refine fun ξ m => thicken_induction m (fun r hr m hm => ?_) fun _ _ => add_mem
    rw [← sum_coord B hr, ← show _ = m from congr(($(B'.sum_repr ⟨m, hm⟩)).1), Submodule.coe_sum, map_sum, map_sum, sum_smul_sum]
    refine sum_mem fun j _ => sum_mem fun k _ => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (coord B j r * B'.repr ⟨m, hm⟩ k) (Submodule.subset_span ⟨(j, k), rfl⟩))
    rw [Submodule.coe_smul, ← algebraMap_smul Y.A (B'.repr _ k), LinearMap.map_smulₛₗ, Map.Linear.commutes, algebraMap_smul, ring_smul, smul_smul_smul_comm]; rfl
  · rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact (mul_le_mul left (right i _ fun _ => l _) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans left)).trans_eq (by ring)⟩

theorem Big.push {E : I → Y.Mod} (b : Big p W E) {φ : Map Y X} [φ.Linear] (g : Gentle φ.pushFunctor)
    (deg : ∀ n v, (∀ k, v k ≤ n) → ∃ w, φ.deg (e.unit v) = f.unit w ∧ ∀ k, w k ≤ n) : Big p W (φ.push <| E ·) :=
  ⟨(g.nice <| b.nice ·), fun c => (b.le c).imp fun _ h i v l => have ⟨w, z, l⟩ := deg _ v l; by rw [(φ.pushLinearEquiv (E i) _).finrank_eq, z]; exact h i w l⟩

theorem Big.fst {E : I → (X.prod Y).Mod} (b : Big p W E) : Big p W ((X.fst Y).push <| E ·) :=
  b.push (gentle_fst X) fun _ v l => ⟨Sum.elim v 0, Prod.ext rfl f.unit_nought.symm, Sum.rec l fun _ => Nat.zero_le _⟩

theorem Big.jet {E : I → X.Mod} (h : Big p W E) (s : Scaled p u) (R : Roomy X a) {b} (l : a ≤ b) : Big p (fun i => W i * S.vol (u i ·)) fun i => (jetOf X (u i) a b).obj (E i) :=
  (h.thicken s _ ((s.slow X).smul a) ((s.slow X).smul b) fun i => (R.thicken (s.pos i) l).nice (h.nice i)).fst

theorem Big.jets {E : I → X.Mod} (h : Big p W E) (s : Scaled p u) (R : Roomy X a) : ∀ {w}, (∀ d ∈ w, 2 * a ≤ d) →
    Big p (fun i => W i * S.vol (u i ·) ^ w.length) fun i => (jetsOf X (u i) a w).obj (E i)
  | [], _ => by simpa [jetsOf]
  | d :: _, l => have l := List.forall_mem_cons.1 l; by simpa only [List.length_cons, pow_succ, mul_assoc] using! (h.jets s R l.2).jet s R (b := d - a) (by omega)

theorem Sums.jets {B : Type*} [AddCommGroup B] {μ : (I → X.Mod) → B} {w : List ℕ} (h : Sums p (fun i => W i * S.vol (u i ·) ^ w.length) μ) (s : Scaled p u) (R : Roomy X a)
    (l : ∀ d ∈ w, 2 * a ≤ d) : Sums p W fun E => μ fun i => (jetsOf X (u i) a w).obj (E i) := fun _ _ _ b x => h (b.jets s R l) fun i => (R.jets (s.pos i) l).seq (x i)

theorem Gauge.twist {μ} {l : Filter I} {w : List ℕ} (H : Gauge (X := X) p (fun i => W i * S.vol (u i ·) ^ w.length) μ l) (s : Scaled p u) (R : Roomy X a) (big : ∀ d ∈ w, 2 * a ≤ d)
    {E : I → X.Mod} (b : Big p W E) {h : I → S.ι → ℕ} (slow : Slow p (e.unit <| h ·)) (small : ∀ n : ℕ, ∀ᶠ i in l, ∀ k, n * h i k ≤ p i) :
    μ (fun i => (jetsOf X (u i) a w).obj ((E i).twist (e.unit (h i)))) = μ fun i => (jetsOf X (u i) a w).obj (E i) := by
  obtain ⟨c, C, le⟩ := H.le
  let J := {x : I × ℕ // ∀ k, x.2 * h x.1 k ≤ p x.1}
  have all : Big (fun j : J => p j.1.1) (W ·.1.1) (E ·.1.1) := ⟨fun _ => b.nice _, fun c => (b.le c).imp fun _ h _ => h _⟩
  obtain ⟨x, size⟩ := ((all.twist (g := fun j => j.1.2 • e.unit (h j.1.1)) ⟨1, fun j => ⟨_, e.unit_times .., by simpa using j.2⟩⟩).jets (u := (u ·.1.1))
    ⟨fun _ => s.pos _, fun _ => s.le _, s.ge.imp fun _ h _ => h _⟩ R big).le c
  have sums := H.sums.jets s R big
  have := eq_of_bounded (sums.poly b slow) ⟨_, .of_forall fun n => le _ x ((b.twist (slow.smul n)).jets s R big) ((small n).mono fun i m => size ⟨(i, n), m⟩)⟩ 1
  simp only [one_smul] at this
  exact this.trans (sums.iso (b.twist (slow.smul 0)) b fun i => Mod.isoOf _ _ (.refl _ _) fun _ _ m => (E i).mem_of_eq m (by module))

theorem Big.exists_kernel {E : I → X.Mod} (h : Big p W E) (s : Scaled p u) (R : TwistLargeForKernels X a) (d w) (l : ∀ c ∈ d :: w, 2 * a ≤ c) : ∃ K : I → (X.prod X).Mod,
    Big p (fun i => W i * S.vol (u i ·) ^ w.length * S.vol (u i ·)) K ∧ (∀ i k x y, AnnihilatesPositiveDegrees (K i) (e.minor k x y ^ ((w.length + 2) * (∑ k, u i k + 1)))) ∧
    ∀ μ : _ → ℝ, Sums p (fun i => W i * S.vol (u i ·) ^ w.length * S.vol (u i ·)) μ → ∀ g, Slow p g →
      μ (fun i => (jetsOf X (u i) a (d :: w)).obj ((E i).twist (g i + w.length • a • e.unit (u i)))) = μ fun i => col (K i) (g i) := by
  have slow (n) := (s.slow X).smul n
  have cone (k) : ((e.system k).deg, (e.system k).deg) ∈ (Embedded.prod (e := e) (e' := e)).cone := e.mem_cone_prod.2 (by simp [← e.unit_single])
  induction w generalizing d with
  | nil =>
    have le : a ≤ d - a := by have := l d; simp at this; omega
    have b := h.thicken s (.id X) (slow a) (slow (d - a)) fun i => (R.thicken (s.pos i) le).nice (h.nice i)
    simp only [List.length_nil, pow_zero, mul_one]
    refine ⟨_, b, fun i k x y => two_mul (∑ k, u i k + 1) ▸ AnnihilatesPositiveDegrees.thicken (x := 0) (by simp [AnnihilatesPositiveDegrees]) _ (b.nice i) (e.minor_mem k x y) (cone k) fun _ =>
      ⟨0, Ideal.mem_sup_right (Ideal.mul_mem_left _ _ ?_)⟩, fun μ sums g z => sums.iso ((h.twist (z.add ((slow a).smul 0))).jet s R.1 le) (b.twist (slow_zero.pair z)).fst fun i => ?_⟩
    · rw [cross_id, Ideal.map_id]; exact Ideal.mem_iSup_of_mem k (Ideal.subset_span ⟨(x, y), rfl⟩)
    rw [zero_smul, add_zero]
    refine (X.fst X).pushFunctor.mapIso (Mod.isoOf _ _ (.refl _ _) ?_)
    rintro t _ ⟨m, k, rfl⟩
    exact ⟨m, ((X.snd X).pull (E i)).mem_of_eq (((X.snd X).pullTwist (E i) (g i)).hom.map_mem k) (add_right_comm ..), rfl⟩
  | cons c w ih =>
    rw [List.forall_mem_cons] at l
    obtain ⟨K, b, dies, val⟩ := ih c l.2
    have le : a ≤ d - a := by omega
    have := base.noetherian
    have t := b.thicken s (X.fst X) (slow a) ((slow (d - a)).pair (slow a)) fun i => (R.lift (s.pos i) le).nice (b.nice i)
    have big := t.push (gentle_push (outer X X) outer_injective finite_outer outer_cone) fun _ v l => ⟨Sum.elim (v ∘ .inl) (Sum.elim 0 (v ∘ .inr)),
      (outer_deg _).trans (Prod.ext rfl (Prod.ext e.unit_nought.symm rfl)), Sum.rec (fun _ => l _) (Sum.rec (fun _ => Nat.zero_le _) fun _ => l _)⟩
    simp only [List.length_cons, pow_succ, ← mul_assoc]
    refine ⟨_, big, fun i k x y => .push _ ?_ outer_injective outer_cone, fun μ sums g z => ?_⟩
    · rw [map_pow, add_right_comm, add_one_mul]
      refine (dies i k x y).thicken _ (t.nice i) ((outer X X).map_mem (e.minor_mem k x y)) (outer_cone _ (cone k)) fun j => ⟨Pi.single k 1, ?_⟩
      have m (x) := Ideal.mem_map_of_mem (cross (X.fst X)).ring (Ideal.mem_iSup_of_mem (S := e.diag) k (Ideal.subset_span ⟨(x, j k), rfl⟩))
      refine Ideal.mem_span_singleton_sup.2 ⟨(X.fst _).ring ((e.system k).val (j k)), _, sub_mem (Ideal.mul_mem_left _ ((X.snd _).ring ((X.snd X).ring ((e.system k).val y))) (m x))
        (Ideal.mul_mem_left _ ((X.snd _).ring ((X.snd X).ring ((e.system k).val x))) (m y)), ?_⟩
      rw [show mon e j (Pi.single k 1) = (e.system k).val (j k) by simp [mon, Pi.single_apply]]
      simp only [Embedded.minor, map_sub, map_mul, pair_fst, pair_snd, Map.comp_ring, RingHom.comp_apply]; ring
    have col := (b.twist (slow_zero.pair (z.add (slow a)))).fst
    refine .trans ?_ <| (val (fun F => μ fun i => (jetOf X (u i) a (d - a)).obj (F i)) (fun _ _ _ b x => sums (b.jet s R.1 le) fun i => (R.jet (s.pos i) le).seq (x i))
      _ (z.add (slow a))).trans (sums.congr (col.jet s R.1 le) (big.twist (slow_zero.pair z)).fst fun i => exists_column ((R.thicken (s.pos i) le).nice (col.nice i)))
    simp only [succ_nsmul', add_assoc]; rfl

end GaussianVarieties.Fibre
