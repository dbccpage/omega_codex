import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.UltrapowerAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.LargeTwistRanks

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory Limits RamanujanBound Filter Topology
open GenericFibreTheory.Rational (Spaces)

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C D : Type*} [Category C] [Abelian C] [Length C] [Category D] [Abelian D] [Length D] {α β G 𝔽 R : Type} [Fintype α] [Fintype β] [Ring R] [Algebra ℚ R] [BigLength R]

structure Summands (X : α → C) (B : C) where
  ι (i : α) : X i ⟶ B
  π (i : α) : B ⟶ X i
  one (i : α) : ι i ≫ π i = 𝟙 _
  zero {i j : α} : i ≠ j → ι i ≫ π j = 0

theorem Summands.rank_eq {X : α → C} {Y : β → C} {A B} (a : Summands X A) (b : Summands Y B) (f : ∀ i j, X i ⟶ Y j) :
    rank (biproduct.matrix f) = rank (∑ i, ∑ j, a.π i ≫ f i j ≫ b.ι j) := by
  have split {α : Type} [Fintype α] {X : α → C} {A} (a : Summands X A) : biproduct.desc a.ι ≫ biproduct.lift a.π = 𝟙 _ :=
    biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => by obtain rfl | n := eq_or_ne i j; exacts [by simp [a.one], by simp [a.zero n, n]]
  have := epi_of_epi_fac (split a); have := mono_of_mono_fac (split b)
  rw [← rank_comp_mono (biproduct.matrix f) (biproduct.desc b.ι), ← rank_epi_comp (biproduct.lift a.π)]
  exact congrArg rank (by rw [biproduct.matrix_desc, biproduct.lift_desc]; simp only [Preadditive.comp_sum])

theorem exists_faithful (X : G → Spaces R) : ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (p : _) (m : ∀ a, X a ∈ p) (U : Ultra p (Spaces S)),
    ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) (f : ∀ i j, X (a i) ⟶ X (b j)),
      rank (biproduct.matrix fun i j => U.map (X := steady (m (a i))) (Y := steady (m (b j))) fun _ => f i j) = rank (biproduct.matrix f) := by
  let Z := Sum.elim X fun a : Σ n, Fin n → G => ⨁ X ∘ a.2
  obtain ⟨S, _, _, _, ⟨U⟩⟩ := exists_ultra Z
  let B (k) : Bounded (.range Z) := steady ⟨k, rfl⟩
  let F (k l) : (Z k ⟶ Z l) →+ (U.obj (B k) ⟶ U.obj (B l)) := (U.map (X := B k) (Y := B l)).comp (Pi.constAddMonoidHom ℕ _)
  have comp {i j k} (f g) : F i j f ≫ F j k g = F i k (f ≫ g) := U.comp (X := B i) (Y := B j) (Z := B k) (fun _ => f) fun _ => g
  have sum {α : Type} [Fintype α] (a : α → G) : ∃ (k : _) (x : Summands (X <| a ·) (Z k)) (y : Summands (fun i => U.obj (B (.inl (a i)))) (U.obj (B k))),
      ∀ i, y.ι i = F (.inl _) k (x.ι i) ∧ y.π i = F k (.inl _) (x.π i) := by
    let e := biproduct.reindex (Fintype.equivFin α).symm (X <| a ·)
    let x : Summands (X <| a ·) (Z (.inr ⟨_, a ∘ (Fintype.equivFin α).symm⟩)) :=
      ⟨(biproduct.ι (X <| a ·) · ≫ e.inv), (e.hom ≫ biproduct.π _ ·), fun _ => by rw [Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_self],
        fun n => by rw [Category.assoc, e.inv_hom_id_assoc, biproduct.ι_π_ne _ n]⟩
    exact ⟨_, x, ⟨fun i => F (.inl _) _ (x.ι i), fun i => F _ (.inl _) (x.π i), fun i => (comp ..).trans ((congrArg _ (x.one i)).trans (U.id (B (.inl (a i))))),
      fun n => (comp ..).trans ((congrArg _ (x.zero n)).trans (map_zero _))⟩, fun _ => ⟨rfl, rfl⟩⟩
  refine ⟨S, _, inferInstance, _, .range Z, fun a => ⟨.inl a, rfl⟩, U, fun a b f => ?_⟩
  obtain ⟨⟨k, x, y, e⟩, l, x', y', e'⟩ := And.intro (sum a) (sum b)
  refine (y.rank_eq y' fun i j => F (.inl _) (.inl _) (f i j)).trans (.trans ?_ (x.rank_eq x' f).symm)
  simp only [e, e', comp, ← map_sum]
  exact tendsto_nhds_unique (U.rank (X := B k) (Y := B l) _) tendsto_const_nhds

variable [AddCommGroup G] [Module ℝ G] [Ring 𝔽]

variable (C) in
structure Early (near : G → AddSubgroup 𝔽) (L : G) where
  obj : G → C
  act (a b : G) : 𝔽 → (obj a ⟶ obj b)
  one (a : G) : act a a 1 = 𝟙 _
  add {a b : G} {s t : 𝔽} : s ∈ near (b - a) → t ∈ near (b - a) → act a b (s + t) = act a b s + act a b t
  mul {a b c : G} {s t : 𝔽} : s ∈ near (b - a) → t ∈ near (c - b) → act a b s ≫ act b c t = act a c (t * s)
  mem {θ : ℝ} : 0 ≤ θ → 1 ∈ near (θ • L)
  kernel (a : G) : ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s ∈ Set.Ioc 0 t, len (obj (a + s • L)) ≤ rank (act (a + s • L) (a + t • L) 1) + ε

namespace Early
variable {near : G → AddSubgroup 𝔽} {L : G} (M : Early C near L) {ε : ℝ}

theorem cauchy (a) (pos : 0 < ε) : ∃ δ > (0 : ℝ), ∀ t ≤ δ, ∀ s ∈ Set.Ioc 0 t, isoError (M.act (a + s • L) (a + t • L) 1) ≤ ε := by
  have small : 0 < ε / 4 := by positivity
  obtain ⟨δ, (z : 0 < δ), h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (M.kernel a _ small)
  have : Nonempty (Set.Ioc 0 δ) := ⟨δ, z, le_rfl⟩
  obtain ⟨u, lt⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ t : Set.Ioc 0 δ, len (M.obj (a + t.1 • L))) small)
  refine ⟨u, u.2.1, fun t l s m => ?_⟩
  have p := m.1.trans_le m.2
  have := ciInf_le (f := fun t : Set.Ioc 0 δ => len (M.obj (a + t.1 • L))) ⟨0, Set.forall_mem_range.2 fun _ => len_nonneg _⟩ ⟨s, m.1, m.2.trans (l.trans u.2.2)⟩
  rw [isoError_eq]; linarith [h u.2 t ⟨p, l⟩, h ⟨p, l.trans u.2.2⟩ s m, rank_le_tgt (M.act (a + t • L) (a + u.1 • L) 1)]

variable {p : Set C} (m : ∀ a, M.obj a ∈ p) (U : Ultra p D)

abbrev rightLimitSequence (a : G) : Bounded p := ⟨fun q => M.obj (a + (1 / (q + 1) : ℝ) • L), fun _ => m _, by
  obtain ⟨δ, z, h⟩ := M.cauchy a one_pos
  refine ⟨len (M.obj (a + δ • L)) + 1, (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const z).mono fun q l => ?_⟩
  replace h := h δ le_rfl _ ⟨Nat.one_div_pos_of_nat, l⟩
  rw [isoError_eq] at h; linarith [rank_le_tgt (M.act (a + (1 / (q + 1) : ℝ) • L) (a + δ • L) 1)]⟩

abbrev right {p' : Set D} (k : ∀ a, U.obj (M.rightLimitSequence m a) ∈ p') : Rows p' near L where
  obj a := U.obj (M.rightLimitSequence m a)
  small := k
  act _ _ s := U.map fun _ => M.act _ _ s
  one _ := (congrArg _ (funext fun _ => M.one _)).trans (U.id _)
  add x y := (congrArg _ (funext fun _ => M.add (by simpa using x) (by simpa using y))).trans (U.map.map_add ..)
  mul x y := (U.comp ..).trans (congrArg _ (funext fun _ => M.mul (by simpa using x) (by simpa using y)))
  mem := M.mem
  thick a := tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (add_nonneg (len_nonneg _) (len_nonneg _)), fun ε pos => by
    obtain ⟨δ, z, h⟩ := M.cauchy a (half_pos pos)
    have size (X) : Tendsto (len <| X.obj ·) (hyperfilter ℕ) (𝓝 (len (U.obj X))) := by simpa [U.id] using U.rank fun q => 𝟙 (X.obj q)
    filter_upwards [Ico_mem_nhdsGE z] with θ o
    rw [isoError_eq]
    refine (le_of_tendsto (((size _).add (size _)).sub ((U.rank _).const_mul 2)) (Nat.hyperfilter_le_atTop ?_)).trans_lt (half_lt_self pos)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.2 o.2)] with q l
    replace h := h _ (le_sub_iff_add_le'.1 l) _ ⟨Nat.one_div_pos_of_nat, le_add_of_nonneg_left o.1⟩
    rwa [add_smul, ← add_assoc, isoError_eq] at h⟩

def IsSteady (a : G) : Prop := Tendsto (fun θ : ℝ => isoError (M.act a (a + θ • L) 1)) (𝓝[>] 0) (𝓝 0)

theorem exists_module (M : Early (Spaces R) near L) {B : Type} [DecidableEq G] [Ring B] {𝒜 : G → AddSubgroup B} [GradedRing 𝒜] {φ : B →+* ℕ → 𝔽}
    (h : ∀ g, ∀ x ∈ 𝒜 g, Rows.HasVanishingExtraDegree near L g (φ x)) : ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (V : GrMod 𝒜 (Spaces S)),
      (∀ a b, ∀ x ∈ 𝒜 (b - a), φ x = 0 → V.act a b x = 0) ∧ ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → G) (b : β → G) (x) (s : α → β → 𝔽),
        (∀ i, M.IsSteady (a i)) → (∀ j, M.IsSteady (b j)) → (∀ i j, x i j ∈ 𝒜 (b j - a i) ∧ s i j ∈ near (b j - a i) ∧ φ (x i j) = fun _ => s i j) →
          mrank a b x V = rank (biproduct.matrix fun i j => M.act (a i) (b j) (s i j)) := by
  obtain ⟨_, _, _, _, _, m, U, one⟩ := exists_faithful M.obj
  obtain ⟨S, _, _, _, _, k, U', two⟩ := exists_faithful (U.obj <| M.rightLimitSequence m ·)
  refine ⟨S, _, inferInstance, _, (M.right m U k).module U' h, fun a b x i e => ?_, fun a b x s p q e => ?_⟩
  · exact ((M.right m U k).act_const U' h i (zero_mem _) e).trans (((M.right m U k).act_const U' h (zero_mem _) (zero_mem _) φ.map_zero).symm.trans (map_zero _))
  simp only [mrank, fun i j => (M.right m U k).act_const U' h (e i j).1 (e i j).2.1 (e i j).2.2]
  let up (a) := U.map (X := steady (m a)) (Y := M.rightLimitSequence m a) fun _ => M.act _ _ 1
  have iso {a} (t : M.IsSteady a) : IsIso (up a) :=
    U.isIso (t.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun _ => Set.mem_Ioi.2 Nat.one_div_pos_of_nat⟩))
  have _ (i) := iso (p i); have _ (j) := iso (q j)
  refine (two a b _).trans (((rank_epi_comp (biproduct.map (up <| a ·)) _).symm.trans (.trans (congrArg rank ?_) (rank_comp_mono _ (biproduct.map (up <| b ·))))).trans (one a b _))
  rw [biproduct.map_matrix, biproduct.matrix_map]
  have mem (a) (q : ℕ) : 1 ∈ near (a + (1 / (q + 1) : ℝ) • L - a) := by rw [add_sub_cancel_left]; exact M.mem (by positivity)
  exact congrArg _ (funext₂ fun i j => (U.comp ..).trans (.trans (congrArg _ (funext fun q => (M.mul (mem _ q) (by simpa using (e i j).2.1)).trans
    (.trans (by rw [mul_one, one_mul]) (M.mul (e i j).2.1 (mem _ q)).symm)))
      (U.comp (X := steady (m (a i))) (Y := steady (m (b j))) (Z := M.rightLimitSequence m (b j)) (fun _ => M.act _ _ (s i j)) fun _ => M.act _ _ 1).symm))

end Early
end FormsAsCovers.Summit.Fibres.Finer
