import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.ThickPart

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound Filter Topology GenericFibreTheory.Test
open FormsAsCovers.Shear.Good (Short)
open FormsAsCovers.Sheaf (KoszulIndex)
attribute [local instance] Abelian.hasFiniteBiproducts

abbrev generic : Filter ℝ := 𝓝[>] 0 ⊓ cocountable

instance : generic.NeBot := (nhdsGT_basis 0).inf_neBot_iff.2 fun _ p _ m => by
  by_contra! e
  exact p.not_ge (Cardinal.Real.Ioo_countable_iff.1 ((mem_cocountable.1 m).mono (Set.disjoint_iff_inter_eq_empty.2 e).subset_compl_right))

variable {G B S : Type} [AddCommGroup G] [Ring B] [SetLike S B] {𝒜 : G → S} {h g : G} [DecidableEq G] [AddSubgroupClass S B] [GradedRing 𝒜]
  {C : Type*} [Category C] [Abelian C] {δ ε : ℝ} {X Y Z : GrMod 𝒜 C} {r n : ℕ} {𝔸 : Axes 𝒜 r} (M : GrMod 𝒜 C) (y : Fin n → Subring.center B)

def gen (a b : G) : (⨁ fun _ : Fin n => M.obj a) ⟶ M.obj b := biproduct.desc (M.act a b <| y ·)

def cogeneratingMap (a b : G) : M.obj a ⟶ ⨁ fun _ : Fin n => M.obj b := biproduct.lift (M.act a b <| y ·)

@[reassoc] theorem gen_map (f : X ⟶ Y) (a b) : (biproduct.map fun _ => f.app a) ≫ gen Y y a b = gen X y a b ≫ f.app b := by ext; simp [gen]

theorem kosMap_comm {a b c d} {u : X.obj a ⟶ Y.obj c} {v : X.obj b ⟶ Y.obj d} (k : ∀ i, X.act a b (𝔸.x i) ≫ v = u ≫ Y.act c d (𝔸.x i)) :
    kosMap 𝔸 X a b ≫ (biproduct.map fun _ => v) = (biproduct.map fun _ => u) ≫ kosMap 𝔸 Y c d :=
  biproduct.hom_ext _ _ fun T => by simp [kosMap_π, kosMap_π_assoc, Preadditive.comp_sum, Preadditive.sum_comp, k]

section
variable [SemiLength C] {y} {c : G} (a : ℤ)

theorem rank_le_homology (T : ShortComplex C) {U V} {j : U ⟶ T.X₂} {p : T.X₂ ⟶ V} (u : j ≫ T.g = 0) (v : T.f ≫ p = 0) : rank (j ≫ p) ≤ len T.homology := by
  simpa using rank_comp_le_mid (T.liftCycles j u ≫ T.homologyπ) (T.homologyι ≫ T.descOpcycles p v)

theorem len_le_gen (m : ∀ i, (y i).1 ∈ 𝒜 (deg 𝔸 g (a + 1) - c)) (k : ∀ j, 𝔸.x j ∈ Ideal.span (.range fun i => (y i).1)) :
    len (M.obj (deg 𝔸 g (a + 1))) ≤ rank (gen M y c (deg 𝔸 g (a + 1))) + koszulHomologyLength 𝔸 g M a := by
  have z (j b) : M.act b _ (𝔸.x j) ≫ cokernel.π (gen M y c (deg 𝔸 g (a + 1))) = 0 := by
    obtain ⟨z, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (k j)
    rw [← e, map_sum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Subring.mem_center_iff.1 (y i).2, ← M.act_comp' (m i), show M.act c _ (y i) = biproduct.ι (fun _ => M.obj c) i ≫ gen M y c _ by simp [gen]]
    simp
  have := rank_le_homology (koszul 𝔸 g M a) (j := biproduct.ι (fun _ : KoszulIndex r => M.obj _) .univ) (p := biproduct.π _ .univ ≫ cokernel.π (gen M y c _))
    (biproduct.hom_ext _ _ fun T => by
      simp only [Category.assoc, kosMap_π, Preadditive.comp_sum, zero_comp]
      exact Finset.sum_eq_zero fun i _ => by simp [show Finset.univ ≠ T.erase i from fun e => by simpa using congr(i ∈ $e)])
    (by simp [kosMap_π_assoc, Preadditive.sum_comp, z])
  rw [biproduct.ι_π_self_assoc, rank_of_epi, len_cokernel] at this
  exact sub_le_iff_le_add'.1 this

theorem len_le_cogeneratingMap (m : ∀ i, (y i).1 ∈ 𝒜 (c - deg 𝔸 g (a + 1))) (k : ∀ j, 𝔸.x j ∈ Ideal.span (.range fun i => (y i).1)) :
    len (M.obj (deg 𝔸 g (a + 1))) ≤ rank (cogeneratingMap M y (deg 𝔸 g (a + 1)) c) + koszulHomologyLength 𝔸 g M a := by
  have z (j b) : kernel.ι (cogeneratingMap M y (deg 𝔸 g (a + 1)) c) ≫ M.act _ b (𝔸.x j) = 0 := by
    obtain ⟨z, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (k j)
    rw [← e, map_sum, Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← M.act_comp (m i), show M.act _ c (y i) = cogeneratingMap M y _ c ≫ biproduct.π _ i by simp [cogeneratingMap]]
    simp
  have := rank_le_homology (koszul 𝔸 g M a) (j := kernel.ι (cogeneratingMap M y _ c) ≫ biproduct.ι (fun _ : KoszulIndex r => M.obj _) ∅) (p := biproduct.π _ ∅)
    (biproduct.hom_ext _ _ fun T => by
      simp only [Category.assoc, kosMap_π, Preadditive.comp_sum, zero_comp]
      refine Finset.sum_eq_zero fun i _ => ?_
      generalize T.erase i = U
      obtain rfl | e := eq_or_ne ∅ U <;> simp [*])
    (by simp [kosMap_π])
  rw [Category.assoc, biproduct.ι_π_self, Category.comp_id, rank_of_mono, len_kernel] at this
  exact sub_le_iff_le_add'.1 this

theorem regularityDefect_eq_len_sub_rank : koszulHomologyLength 𝔸 g M a = 2 ^ (r + 1) * len (M.obj (deg 𝔸 g (a + 1))) - rank (kosMap 𝔸 M (deg 𝔸 g a) (deg 𝔸 g (a + 1))) -
    rank (kosMap 𝔸 M (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1))) := (len_homology _).trans (by simp)

variable (𝔸 g) in
theorem flaw_le_of_shortExact (e : Short X Y Z) : koszulHomologyLength 𝔸 g Y a ≤ koszulHomologyLength 𝔸 g X a + koszulHomologyLength 𝔸 g Z a ∧
    koszulHomologyLength 𝔸 g X a ≤ koszulHomologyLength 𝔸 g Y a + 2 ^ (r + 1) * len (Z.obj (deg 𝔸 g a)) ∧ koszulHomologyLength 𝔸 g Z a ≤ koszulHomologyLength 𝔸 g Y a + 2 ^ (r + 1) * len (X.obj (deg 𝔸 g (a + 1 + 1))) := by
  have l (a) : 2 ^ (r + 1) * len (Y.obj a) = 2 ^ (r + 1) * len (X.obj a) + 2 ^ (r + 1) * len (Z.obj a) :=
    by rw [← mul_add]; exact congrArg _ ((e.map (GrMod.eval 𝒜 C a)).add isAdditive_len)
  obtain ⟨f, p, w, e⟩ := e
  have := e.mono_f; have := e.epi_g
  have u (a b) := kosMap_comm (𝔸 := 𝔸) fun _ => f.comm a b _
  have v (a b) := kosMap_comm (𝔸 := 𝔸) fun _ => p.comm a b _
  have k (a b) : rank (kosMap 𝔸 X a b) + rank (kosMap 𝔸 Z a b) ≤ rank (kosMap 𝔸 Y a b) ∧
      rank (kosMap 𝔸 Y a b) ≤ rank (kosMap 𝔸 X a b) + 2 ^ (r + 1) * len (Z.obj a) ∧
      rank (kosMap 𝔸 Y a b) ≤ rank (kosMap 𝔸 Z a b) + 2 ^ (r + 1) * len (X.obj b) := by
    have x := rank_frobenius (biproduct.map fun _ => f.app a) (kosMap 𝔸 Y a b) (biproduct.map fun _ => p.app b)
    have y := rank_sylvester (biproduct.map fun _ => f.app a) (kosMap 𝔸 Y a b)
    have z := rank_sylvester (kosMap 𝔸 Y a b) (biproduct.map fun _ => p.app b)
    rw [← reassoc_of% u, show (biproduct.map fun _ : KoszulIndex r => f.app b) ≫ (biproduct.map fun _ => p.app b) = 0 from
      biproduct.hom_ext _ _ (by simp [← GrMod.comp_app, w])] at x
    simp [← u, v, rank_of_mono (f.app _), rank_of_epi (p.app _)] at x y z
    exact ⟨x, by linarith [l a], by linarith [l b]⟩
  obtain ⟨⟨_, _, _⟩, _, _, _⟩ := And.intro (k (deg 𝔸 g a) (deg 𝔸 g (a + 1))) (k (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)))
  simp only [regularityDefect_eq_len_sub_rank]
  refine ⟨?_, ?_, ?_⟩ <;> linarith [l (deg 𝔸 g (a + 1))]

theorem rank_split {K A F A' D D' F' : C} {ι : K ⟶ A} {π : A ⟶ F} (w : ι ≫ π = 0) {s : A' ⟶ A} {φ : A ⟶ D} {φ' : A' ⟶ D'} {t : D' ⟶ D}
    (e : φ' ≫ t = s ≫ φ) (p : D ⟶ F') : rank φ ≤ rank (ι ≫ φ) + rank (φ ≫ p) + (len A - rank ι - rank (s ≫ π)) + (rank t - rank (t ≫ p)) := by
  have x := rank_frobenius biprod.inl (biprod.desc ι s) π
  have y := rank_comp_le_right biprod.inr (biprod.desc ι s ≫ π)
  have z := rank_add_le (biprod.fst ≫ ι ≫ φ) (biprod.snd ≫ s ≫ φ)
  have u := rank_frobenius φ' t p
  rw [show biprod.fst ≫ ι ≫ φ + biprod.snd ≫ s ≫ φ = biprod.desc ι s ≫ φ by ext <;> simp] at z
  rw [reassoc_of% e, e] at u
  simp [w] at x y z
  linarith [rank_sylvester (biprod.desc ι s) φ, rank_comp_le_right s (φ ≫ p)]
end

variable [Module ℝ G] {y}

theorem generic_sub {p : G → Prop} {a : G} (k : ∀ᶠ t : ℝ in cocountable, p (a + t • h)) : ∀ᶠ t in generic, p (a - t • h) :=
  Eventually.filter_mono inf_le_right <| mem_cocountable.2 <| ((mem_cocountable.1 k).preimage neg_injective).mono fun t => by simp [sub_eq_add_neg]

namespace Narrow
variable {N : Narrow 𝒜 h}
section
variable [SemiLength C] {M} {c d : G}

theorem OntoAt.gen (k : N.OntoAt M c) (m : ∀ i, (y i).1 ∈ 𝒜 (d - c)) (p : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, rank (gen M y c d) ≤ rank (M.act (d - δ • h) d s) + ε := by
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p n
  filter_upwards [k η q] with δ k s i
  have := rank_sylvester (biproduct.map fun _ => M.act (c - δ • h) c s) (Thick.gen M y c d)
  rw [show _ ≫ Thick.gen M y c d = Thick.gen M y (c - δ • h) (d - δ • h) ≫ M.act _ d s from biproduct.hom_ext' _ _ fun j => by
    simpa [Thick.gen] using act_comm M (Subring.mem_center_iff.1 (y j).2 s) (mem_sub (a := c - δ • h) (b := c) i) (by simpa using m j) d] at this
  simp at this
  linear_combination this + l + (n : ℝ) * k s i + rank_comp_le_right (Thick.gen M y (c - δ • h) (d - δ • h)) (M.act _ d s)

theorem cogeneratingMap_comm (m : ∀ i, (y i).1 ∈ 𝒜 (c - d)) {s} (i : s ∈ N.sec δ) {c' d'} (e : d' - d = δ • h := by module) :
    cogeneratingMap M y d c ≫ (biproduct.map fun _ => M.act c c' s) = M.act d d' s ≫ cogeneratingMap M y d' c' := biproduct.hom_ext _ _ fun j => by
  simpa [cogeneratingMap] using (act_comm M (Subring.mem_center_iff.1 (y j).2 s) (mem_sub i e) (m j) c').symm

theorem InjectiveAt.eventually_rank_cogeneratingMap_le (k : N.InjectiveAt M c) (m : ∀ i, (y i).1 ∈ 𝒜 (c - d)) (p : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, rank (cogeneratingMap M y d c) ≤ rank (M.act d (d + δ • h) s) + ε := by
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p n
  filter_upwards [k η q] with δ k s i
  have := rank_sylvester (Thick.cogeneratingMap M y d c) (biproduct.map fun _ => M.act c (c + δ • h) s)
  rw [cogeneratingMap_comm m i (d' := d + δ • h)] at this
  simp at this
  linear_combination this + l + (n : ℝ) * k s i + rank_comp_le_left (M.act d _ s) (Thick.cogeneratingMap M y (d + δ • h) (c + δ • h))

theorem IsThick.thickAt (k : N.IsThick M) (fac : Factors h 𝔸) {a} (z : koszulHomologyLength 𝔸 g M a = 0) : N.ThickAt M (deg 𝔸 g (a + 1)) := by
  obtain ⟨δ, ⟨n, y, m, e⟩, u, v⟩ := ((fac.filter_mono inf_le_left).and
    ((generic_sub (k (deg 𝔸 g (a + 1)))).and ((k (deg 𝔸 g (a + 1))).filter_mono inf_le_right))).exists
  exact ⟨fun ε p => (v.1.eventually_rank_cogeneratingMap_le (y := y) (d := deg 𝔸 g (a + 1)) (by simpa) p).mono fun _ l s i => by
      linarith [l s i, len_le_cogeneratingMap M a (g := g) (c := deg 𝔸 g (a + 1) + δ • h) (by simpa) e],
    fun ε p => (u.2.gen (y := y) (d := deg 𝔸 g (a + 1)) (by simpa) p).mono fun _ l s i => by
      linarith [l s i, len_le_gen M a (g := g) (c := deg 𝔸 g (a + 1) - δ • h) (by simpa) e]⟩
end

variable [Length C] [CauchyComplete C] (N g) (fac : Factors h 𝔸)
include fac

theorem onto_part (a : ℤ) (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ s ∈ N.sec δ, letI d := deg 𝔸 g (a + 1)
    N.thickLength M d ≤ rank (M.act (d - δ • h) d s ≫ N.toRow M d) + koszulHomologyLength 𝔸 g M a + ε := by
  obtain ⟨t, ⟨n, y, m, e⟩, u⟩ := ((fac.filter_mono inf_le_left).and (generic_sub (N.isThick_part M (deg 𝔸 g (a + 1))))).exists
  have k := len_le_gen M a (g := g) (c := deg 𝔸 g (a + 1) - t • h) (by simpa) e
  generalize deg 𝔸 g (a + 1) = d at *
  filter_upwards [u.2.gen (y := y) (d := d) (by simpa) p] with δ l s i
  have x := rank_sylvester (gen M y (d - t • h) d) ((N.toPart M).app d)
  rw [← gen_map, rank_epi_comp, rank_of_epi ((N.toPart M).app d), len_row] at x
  rw [← toRow_act, rank_epi_comp]
  replace l : _ ≤ rank (N.rowAct M (d - δ • h) d s) + ε := l s i
  linarith

theorem into_part (a : ℤ) (p : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∃ s ∈ N.sec δ, letI d := deg 𝔸 g (a + 1)
    rank (M.act (d - δ • h) d s) ≤ rank (M.act (d - δ • h) d s ≫ N.toRow M d) + koszulHomologyLength 𝔸 g M a + ε := by
  obtain ⟨t, ⟨n, y, m, e⟩, u⟩ := ((fac.filter_mono (inf_le_left : generic ≤ _)).and ((N.eventually_good M (deg 𝔸 g (a + 1))).filter_mono inf_le_right)).exists
  have k := len_le_cogeneratingMap M a (g := g) (c := deg 𝔸 g (a + 1) + t • h) (by simpa) e
  generalize deg 𝔸 g (a + 1) = d at *
  replace m : ∀ i, (y i).1 ∈ 𝒜 (d + t • h - d) := by simpa
  generalize d + t • h = c at *
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (3 * n)
  filter_upwards [u.through η q, N.toRow_gap M c q ∅, self_mem_nhdsWithin] with δ v ⟨x, j, _, w⟩ o
  obtain ⟨s, i, b⟩ := u.into η q δ o
  have x₁ := rank_frobenius (cogeneratingMap M y (d - δ • h) (c - δ • h)) (biproduct.map fun _ => M.act _ c s) (biproduct.map fun _ => N.toRow M c)
  have e₁ := cogeneratingMap_comm (M := M) (y := y) (c := c - δ • h) (d := d - δ • h) (c' := c) (d' := d) (by simpa) i
  have e₂ : cogeneratingMap M y d c ≫ (biproduct.map fun _ => N.toRow M c) = N.toRow M d ≫ cogeneratingMap ((N.part C).obj M) y d c := by ext; simp [cogeneratingMap]
  rw [reassoc_of% e₁, e₁, e₂, ← Category.assoc, show (biproduct.map fun _ : Fin n => M.act (c - δ • h) c s) ≫ (biproduct.map fun _ => N.toRow M c) =
    biproduct.map fun _ => M.act _ c s ≫ N.toRow M c from biproduct.hom_ext _ _ (by simp)] at x₁
  simp only [rank_biproduct_map, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at x₁
  exact ⟨s, i, by
    linear_combination x₁ + k + l + rank_sylvester (M.act (d - δ • h) d s) (cogeneratingMap M y d c) +
      rank_comp_le_left (M.act (d - δ • h) d s ≫ N.toRow M d) (cogeneratingMap ((N.part C).obj M) y d c) +
      (n : ℝ) * (b + v s i x j + w + rank_le_gap (M.act (c - δ • h) c s) (N.toRow M c) (M.act c (c + δ • h) x))⟩

theorem rank_kosMap_le (a : ℤ) : letI k (M : GrMod 𝒜 C) := rank (kosMap 𝔸 M (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)))
    k M ≤ k ((N.thin C).obj M) + k ((N.part C).obj M) + 2 ^ (r + 1) * (koszulHomologyLength 𝔸 g M a + koszulHomologyLength 𝔸 g M (a + 1)) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (2 * 2 ^ (r + 1))
  obtain ⟨δ, u, s, m, v⟩ := ((N.onto_part g M fac a q).and (N.into_part g M fac (a + 1) q)).exists
  have e := deg_succ 𝔸 g (a + 1)
  generalize deg 𝔸 g (a + 1 + 1) = d at *
  generalize deg 𝔸 g (a + 1) = c at *
  have k := rank_split (ι := biproduct.map fun _ : KoszulIndex r => (kernel.ι (N.toPart M)).app c) (π := biproduct.map fun _ => (N.toPart M).app c)
    (biproduct.hom_ext _ _ fun _ => by
      simp only [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, zero_comp]
      exact (_ ≫= GrMod.congr_app (kernel.condition (N.toPart M)) c).trans comp_zero)
    (kosMap_comm (𝔸 := 𝔸) fun i => act_comm M (a := c - δ • h) (b := d - δ • h) (c := c) (𝔸.central i s) (by simpa [← e] using 𝔸.mem i) (mem_sub m) d)
    (biproduct.map fun _ => (N.toPart M).app d)
  have comp {U V W : C} (f : U ⟶ V) (g : V ⟶ W) : (biproduct.map fun _ : KoszulIndex r => f) ≫ (biproduct.map fun _ => g) = biproduct.map fun _ => f ≫ g :=
    biproduct.hom_ext _ _ (by simp)
  rw [← kosMap_comm fun _ => (kernel.ι (N.toPart M)).comm .., kosMap_comm fun _ => (N.toPart M).comm .., rank_comp_mono,
    rank_epi_comp (biproduct.map fun _ => (N.toPart M).app c), comp, comp] at k
  simp only [rank_biproduct_map, len_biproduct, Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
    rank_of_mono ((kernel.ι (N.toPart M)).app c), N.len_thin M c] at k
  push_cast at k
  linear_combination k + l + 2 ^ (r + 1) * (u s m + v)

theorem flaw_thin_add_flaw_part_le {a : ℤ} {η : ℝ} (k : ∀ n, a - 1 ≤ n → n ≤ a + 1 → koszulHomologyLength 𝔸 g M n ≤ η) :
    koszulHomologyLength 𝔸 g ((N.thin C).obj M) a + koszulHomologyLength 𝔸 g ((N.part C).obj M) a ≤ (4 * 2 ^ (r + 1) + 1) * η := by
  obtain ⟨a, rfl⟩ : ∃ b, b + 1 = a := ⟨a - 1, by simp⟩
  rw [regularityDefect_eq_len_sub_rank, regularityDefect_eq_len_sub_rank, len_thin, len_row]
  linear_combination N.rank_kosMap_le g M fac a + N.rank_kosMap_le g M fac (a + 1) - regularityDefect_eq_len_sub_rank (𝔸 := 𝔸) (g := g) M (a + 1) +
    (2 * 2 ^ (r + 1) + 1) * k (a + 1) (by omega) (by omega) + 2 ^ (r + 1) * (k a (by omega) (by omega) + k (a + 1 + 1) (by omega) le_rfl)

end Narrow
end FormsAsCovers.Language.Thick
