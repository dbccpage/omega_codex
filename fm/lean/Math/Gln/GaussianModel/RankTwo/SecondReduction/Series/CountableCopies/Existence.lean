import Gln.GaussianModel.RankTwo.SecondReduction.Series.CountableCopies.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.Series.ValuedEmbeddings.Main

noncomputable section
namespace RankTwoForms.Integers.Series
open GaussianFoundations GaussianFoundations.Galois Maass Points Planes Filter Topology ValuedField Set
open Maass.Reduction.ValuationRanks.Valuations (ord Numbers)

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  (Φ : HugePrime Q W) {G : Type} [Countable G] {s : G → Type} [∀ g, Finite (s g)]

def resembling : Filter (Far W) := countableGenerate
  {T | ∃ E : PrimePlace L → Prop, (∀ᶠ i in Φ.𝒰, E (Φ.p i, Φ.v i)) ∧ {F : Far W | ∀ᶠ i in F.𝒰, E (F.p i, F.v i)} = T}

instance : CountableInterFilter (resembling Φ) := inferInstanceAs (CountableInterFilter (countableGenerate _))

omit [HasCopies L] in
theorem eventually_resembling (E : PrimePlace L → Prop) :
    ∀ᶠ F in resembling Φ, (∀ᶠ i in Φ.𝒰, E (Φ.p i, Φ.v i)) → ∀ᶠ i in F.𝒰, E (F.p i, F.v i) :=
  eventually_imp_distrib_left.2 fun h => CountableGenerateSets.basic ⟨E, h, rfl⟩

theorem frequently_resembling : ∃ᶠ F in resembling Φ, Countable F.I ∧ F.Principal ∧ F.HasUnit Q Φ.unit := fun m => by
  obtain ⟨T, l, c, h⟩ := mem_countableGenerate_iff.1 m
  have := c.to_subtype
  choose E e d using fun t : T => l t.2
  let r (x : PrimePlace L) := Q.unit x / ord (power W x.1 1) x.2
  let k := comap (fun x : PrimePlace L => (x.1 : ℕ)) atTop ⊓ comap r (𝓝 Φ.unit) ⊓ 𝓟 {x | 0 < Q.unit x} ⊓ ⨅ t, 𝓟 {x | E t x}
  have large := tendsto_inf.1 (Φ.huge.mono_right Q.hugeFor_le_large)
  have : Tendsto (fun i => (Φ.p i, Φ.v i)) Φ.𝒰 k := by
    simp only [k, tendsto_inf, tendsto_iInf, tendsto_comap_iff]
    exact ⟨⟨⟨RayPrime.tendsto_val.comp (tendsto_comap_iff.1 large.1), Φ.tendsto_unit⟩, large.2⟩,
      fun t => tendsto_principal.2 (e t)⟩
  obtain ⟨x, t, principal⟩ := exists_seq_forall_of_frequently (p := fun x : PrimePlace L => x.1.Principal) (this.frequently (.of_forall Φ.principal))
  replace t := t.mono_left Nat.hyperfilter_le_atTop
  simp only [k, tendsto_inf, tendsto_iInf, tendsto_comap_iff, tendsto_principal] at t
  obtain ⟨⟨⟨p, u⟩, pos⟩, t⟩ := t
  obtain ⟨V, -⟩ := ValuedLimits.of_places (hyperfilter ℕ) (fun _ => L) (fun n => Numbers.power W (x n).1 one_pos) (x · |>.2) (θ := fun _ => 1) <|
    (pos.and (u.eventually_const_lt Φ.unit_pos)).mono fun _ h => ⟨(div_pos_iff_of_pos_left h.1).1 h.2, one_pos⟩
  exact @h ⟨ℕ, hyperfilter ℕ, (x · |>.1), (x · |>.2), p, by simpa using V⟩ (fun U m => (d ⟨U, m⟩).le (t _)) ⟨(inferInstance : Countable ℕ), ⟨principal⟩, Φ.unit_pos, u⟩

theorem eventually_exists_copy {S : G → Set Site} (f : ∀ g, (S g).Finite) (N : Set G) (A : ∀ g, RayPrime → L.Sub (s g)) (a : ∀ g p, On (S g) (A g p)) :
    ∀ᶠ F in resembling Φ, ∀ X : ∀ g, Φ.Star.Sub (s g), (∀ g, On (S g) (X g)) → Twists X →
      (∀ g ∈ N, X g = Φ.named (A g)) → ∃ σ : PartialFieldEmb (.gen X) F.K, σ.IsValued ∧ ∀ g ∈ N, σ (X g) = value F (A g) := by
  classical
  have r := countable_iUnion (f · |>.countable)
  obtain ⟨V, v, inf, d⟩ := exists_infinite_off r
  obtain ⟨p, all⟩ := exists_valued_emb_of_countable_copies f (r.union v)
  let C := (Σ n, BlockTest (Fin n) (ℕ ⊕ Bool) s) × {θ : ℚ // (0 : ℝ) < θ}
  let val {L : Lin} [Tensor L] (t : Tests L) (c : C) := c.1.2.value p t c.2.1
  refine (eventually_countable_forall.2 fun T : Finset (C × ℚ × ℚ) => eventually_resembling Φ fun x => ∃ B, (∀ g, On ((⋃ g, S g) ∪ V) (B g)) ∧
    (∀ g ∈ N, B g = A g x.1) ∧ ∀ c ∈ T, val (testAt (power W x.1 1) x.2) c.1 B ∈ Icc (c.2.1 : ℝ) c.2.2).mono fun F h X o tw named => ?_
  have terms (g : G) : ∃ Y : ℕ → Φ.I → L.Sub (s g), (∀ n i, On ((⋃ g, S g) ∪ V) (Y n i)) ∧ Φ.pow.lim (fun n => Φ.limit.lim (Y n)) = X g ∧
      (g ∈ N → ∀ n i, Y n i = A g (Φ.p i)) := by
    by_cases m : g ∈ N
    · exact ⟨_, fun _ _ => On.inl (On.mono (a g _) (subset_iUnion S g)), ((named g m).trans (Φ.pow.diag_apply ..)).symm, by simp⟩
    · simpa [m] using HugePrime.exists_terms (On.mono (o g) (subset_iUnion S g)) r inf d
  choose Y y e n using terms
  obtain ⟨B, b, k, z⟩ := SaturatedField.exists_of_near (fun _ => (⋃ g, S g) ∪ V) (fun B => ∀ g ∈ N, B g = value F (A g))
    (fun c B => |val (.of F.K) c B - val (.of _) c X|) (h := fun c => by have := c.2.2; simp only [val, BlockTest.value, Tests.of]; is_test) fun T ε pos => by
      choose lo l l' using fun c => exists_rat_btwn (sub_lt_self (val (.of _) c X) pos)
      choose hi m m' using fun c => exists_rat_btwn (lt_add_of_pos_right (val (.of _) c X) pos)
      obtain ⟨j, t⟩ := (T.eventually_all.2 fun c _ => (funext e ▸ c.1.2.tendsto_value Φ.pow p c.2.2 (X := fun g n => Φ.limit.lim (Y g n))
        inferInstance).eventually_mem (Ioo_mem_nhds (l' c) (m c))).exists
      simp only [mul_one] at t
      have w := h (T.image fun c => (c, lo c, hi c)) <| (T.eventually_all.2 fun c m => (c.1.2.tendsto_value Φ.limit p c.2.2
        fun g => .of_on (r.union v) (y g j)).eventually_mem (Icc_mem_nhds (t c m).1 (t c m).2)).mono
          fun i k => ⟨(Y · j i), (y · j i), (n · · j i), Finset.forall_mem_image.2 k⟩
      obtain ⟨B, b⟩ := (w.mono fun _ ⟨B, o, h⟩ => ⟨⟨B, o⟩, h⟩ : ∀ᶠ i in F.𝒰, ∃ B : {B : ∀ g, L.Sub (s g) // ∀ g, On ((⋃ g, S g) ∪ V) (B g)},
        (∀ g ∈ N, B.1 g = A g (F.p i)) ∧ ∀ c ∈ T.image fun c => (c, lo c, hi c), val (testAt (power W (F.p i) 1) (F.v i)) c.1 B ∈ Icc (c.2.1 : ℝ) c.2.2).choice
      have has (g) : HasLim fun i => (B i).1 g := .of_on (r.union v) fun i => (B i).2 g
      refine ⟨fun g => F.limit.lim fun i => (B i).1 g, fun g => F.limit.on_lim (.of_forall fun i => (B i).2 g),
        fun g m => have := HasLim.comp (A g) F.p; F.limit.lim_congr (b.mono fun _ h => h.1 g m), fun c k => ?_⟩
      have := isClosed_Icc.mem_of_tendsto (c.1.2.tendsto_value F.limit p c.2.2 has) (b.mono fun _ h => Finset.forall_mem_image.1 h.2 k)
      exact abs_le.2 ⟨by linarith [this.1, l c], by linarith [this.2, m' c]⟩
  obtain ⟨σ, v, e⟩ := all o b tw fun n T θ q => sub_eq_zero.1 (abs_nonpos_iff.1 (z (⟨n, T⟩, ⟨θ, mod_cast q⟩)))
  exact ⟨σ, v, fun g m => (e g).trans (k g m)⟩

theorem eventually_copy (A : ∀ g, RayPrime → L.Sub (s g)) (a : ∀ g, ∃ S : Set Site, S.Finite ∧ ∀ p, On S (A g p)) {B} (p : IsPart B) :
    ∀ᶠ F in resembling Φ, ∃ σ : Φ.Copy F, B ≤ σ.field ∧ ∀ g, σ.IsLimitRepresentation (A g) := by
  choose S f a using a
  obtain ⟨I, _, u, _, X, x, rfl⟩ := p
  choose U f' x using x
  let t : G ⊕ ℚ ⊕ I → Type := Sum.elim s (Sum.elim (fun _ => Unit ⊕ Unit) u)
  let T : G ⊕ ℚ ⊕ I → Set Site := Sum.elim S (Sum.elim (fun _ => ∅) U)
  have : ∀ g, Finite (t g) := by rintro (_ | _ | _) <;> dsimp [t] <;> infer_instance
  have fin : ∀ g, (T g).Finite := Sum.rec f (Sum.rec (fun _ => finite_empty) f')
  refine (eventually_exists_copy (s := t) Φ fin (range .inl) (Sum.rec A fun _ _ => ⊤) (Sum.rec a fun _ _ => Class.top _)).mono fun F h => ?_
  let Z : ∀ g, Φ.Star.Sub (t g) := Sum.rec (fun g => Φ.named (A g)) (Sum.rec (fun t : ℚ => scalarGraph t) X)
  have o (g : G) : On (S g) (Φ.named (A g)) := have := HasLim.comp (A g) Φ.p; Φ.diag.on (Φ.limit.on_lim (.of_forall fun _ => a g _))
  have z : ∀ g, On (T g) (Z g) := Sum.rec o (Sum.rec (fun t => (on_iff countable_empty).2 fun g _ => perm_scalarGraph g t) x)
  obtain ⟨σ, v, e⟩ := h Z z (fun t p => ⟨.inr (.inl t), _, map_lat_scalarGraph (mod_cast p)⟩) (forall_mem_range.2 fun _ => rfl)
  exact ⟨⟨_, σ, v, .gen fun g => ⟨_, fin g, z g⟩, .of_scalar fun t => SubField.gen_self Z (.inr (.inl t))⟩,
    SubField.gen_le.2 fun k => SubField.gen_self Z (.inr (.inr k)), fun g => ⟨SubField.gen_self Z (.inl g), e _ ⟨g, rfl⟩⟩⟩

instance : (scenes Φ).NeBot := forall_mem_nonempty_iff_neBot.1 fun U m => by
  obtain ⟨T, l, c, h⟩ := mem_countableGenerate_iff.1 m
  obtain ⟨f, e⟩ := countable_iff_exists_subset_range.1 c
  have k (n) : ∃ (ι : Type) (_ : Finite ι) (A : RayPrime → L.Sub ι) (B : _) (R : Far W → Prop), (∃ S : Set Site, S.Finite ∧ ∀ p, On S (A p)) ∧ IsPart B ∧
      (∀ᶠ F in resembling Φ, R F) ∧ ∀ x : Scene Φ, R x.F → B ≤ x.σ.field → x.σ.IsLimitRepresentation A → f n ∈ T → x ∈ f n := by
    have a : ∃ S : Set Site, S.Finite ∧ ∀ _ : RayPrime, On S (⊤ : L.Sub Unit) := ⟨∅, finite_empty, fun _ => Class.top _⟩
    have b := IsPart.single (X := (⊤ : Φ.Star.Sub Unit)) (Class.top _)
    by_cases t : f n ∈ T
    · obtain ⟨⟨s, k⟩ | ⟨ι, _, A, S, f, o⟩ | ⟨B, p⟩, e⟩ := l t
      · exact ⟨_, _, _, _, _, a, b, (eventually_resembling Φ (· ∈ s)).mono fun _ h => h k, fun _ r _ _ _ => e.le r⟩
      · exact ⟨ι, _, A, _, _, ⟨S, f, o⟩, b, eventually_true _, fun _ _ _ r _ => e.le r⟩
      · exact ⟨_, _, _, B, _, a, p, eventually_true _, fun _ _ r _ _ => e.le r⟩
    · exact ⟨_, _, _, _, _, a, b, eventually_true _, fun _ _ _ _ m => (t m).elim⟩
  choose ι _ A B R a b r k using k
  obtain ⟨F, ⟨_, _, u⟩, r, σ, b, a⟩ := ((frequently_resembling Φ).and_eventually ((eventually_countable_forall.2 r).and (eventually_copy Φ A a (.iSup b)))).exists
  refine ⟨⟨F, u, σ⟩, h fun V m => ?_⟩
  obtain ⟨n, rfl⟩ := e m
  exact k n _ (r n) (iSup_le_iff.1 b n) (a n) m

end RankTwoForms.Integers.Series
