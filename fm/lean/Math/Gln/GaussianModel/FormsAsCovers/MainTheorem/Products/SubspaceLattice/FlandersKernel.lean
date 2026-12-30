import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.TameFormulaUnions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Flanders

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e g : Point} {W : Stage F}
  {I J I' J' : W.Part} {𝒟 : Family W} {η : ℝ}

theorem exists_general_map {K G κ : Type} [OpField K] [Algebra ℚ K] [AddCommMonoid G] [Fintype κ] {V U : κ → Type} [∀ k, AddCommGroup (V k)] [∀ k, Module Kᵐᵒᵖ (V k)]
    [∀ k, Module.Finite Kᵐᵒᵖ (V k)] [∀ k, AddCommGroup (U k)] [∀ k, Module Kᵐᵒᵖ (U k)] (f : ∀ k, G →+ V k →ₗ[Kᵐᵒᵖ] U k) (N : ∀ k, Submodule Kᵐᵒᵖ (V k))
    (A : ∀ k, Submodule Kᵐᵒᵖ (U k)) (p : 0 < η) : ∃ z, ∀ x k, xs ((N k ⊓ (A k).comap (f k z)).map (f k x)) ((N k).map (f k z) ⊔ A k) ≤ η := by
  classical
  have fin : Rk (⊤ : Submodule Kᵐᵒᵖ (∀ k, N k)) ⊥ ≠ ⊤ := by
    rw [← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, Rk.pi]; simp [Rk_finite]
  obtain ⟨z, h⟩ := Free.exists_greatest fin ⟨⟨fun x => LinearMap.piMap fun k => (A k).mkQ ∘ₗ f k x ∘ₗ (N k).subtype, by simp only [map_zero]; rfl⟩,
    fun _ _ => by simp only [map_add]; rfl⟩ (ENNReal.ofReal_pos.2 p).ne'
  refine ⟨z, fun x k => ENNReal.toReal_le_of_le_ofReal p.le (le_trans ?_ ((Rk.map_le (.proj k) _ _).trans (h x)))⟩
  refine (Rk.anti_right (sup_le_sup_left (Submodule.ker_mkQ _).le _)).trans ((Rk.map_map _ _ _).ge.trans (Rk.mono ?_ ?_))
  · rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    refine ⟨_, ⟨Pi.single k ⟨v, m.1⟩, funext fun j => ?_, rfl⟩, by simp⟩
    obtain rfl | ne := eq_or_ne j k
    exacts [by simpa using! m.2, by simp [ne]]
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, ⟨_, (v k).2, rfl⟩, rfl⟩

namespace Stage

theorem exists_single (g) (I : W.Part) : ∃ N, Sits g I (.principal N) ∧ Sits g (.principal N) I := by
  choose A mem near using fun m : ℕ => ((eventually_mem I).and (eventually_excess_lt₂ g I (Nat.one_div_pos_of_nat (n := m)))).exists
  let N m := (Finset.range m).sup A
  obtain ⟨f, t, l⟩ := F.exists_diagonal fun m => ((N m).tendsto_size g).eventually_le_const (u := I.size g + 1 / (m + 1))
    ((le_value (Sub.size_mono g) ((I.finsetSup_mem_iff).2 fun j _ => mem j)).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat))
  let Z : W.Sub := fun n => N (f n) n
  have a : Sits g I (.principal Z) := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun m =>
    ((Sits.of_le le_rfl).excess_le_excess₂ (le_of_tendsto (tendsto_excess₂ g (A m) Z) ((t.eventually_gt_atTop m).mono fun n k => by
      rw [term_eq, relLength_eq_zero_of_le (Finset.le_sup (f := A) (Finset.mem_range.2 k) n _), zero_div]))).trans (near m).le
  have b := le_of_tendsto_of_tendsto (Z.tendsto_size g) ((tendsto_one_div_add_atTop_nhds_zero_nat.comp t).const_add _) l
  exact ⟨Z, a, show _ ≤ _ by linarith [size_sub g (.principal Z) I, a.eq, Z.size_principal g]⟩

theorem Sits.map (h : Sits g I J) (z : W.Scalar e) : Sits (g + e) (z.endo.map I) (z.endo.map J) := (z.excess_scalar_map_le ..).trans h

theorem Sits.comap (h : Sits (g + e) I J) (z : W.Scalar e) : Sits g (z.endo.comap I) (z.endo.comap J) :=
  (z.scalar_excess_map_eq_comap ..).ge.trans (h.mono (z.endo.gc.l_u_le I) le_rfl)

variable (W) in
def scalars (e : Point) (n : ι) := (Subring.center (W.Y n).Ring).toAddSubgroup ⊓ (W.Y n).all.sec (F.deg e n)

variable (W) in
def scalarAct (e n a b) : W.scalars e n →+ (W.M n).obj a →ₗ[(W.Y n).Cᵐᵒᵖ] (W.M n).obj b :=
  .mk' (fun x => ((W.M n).act a b ((W.Y n).all.of (F.deg e n) x)).hom) fun x y => by simp [of_add x.2.2 y.2.2]

def Scalar.of (z : ∀ n, W.scalars e n) : W.Scalar e := ⟨fun n => ⟨_, (z n).2.1⟩, fun n => (z n).2.2⟩

theorem exists_general_of {κ : Type} [Fintype κ] {G : ι → Type} [∀ n, AddCommMonoid (G n)] (f : ∀ n, G n →+ W.scalars e n) (g : κ → Point) (I J : κ → W.Part) :
    letI u (z : ∀ n, G n) := (Scalar.of fun n => f n (z n)).endo
    ∃ z, ∀ x k, Sits (g k + e) ((u x).map (I k ⊓ (u z).comap (J k))) ((u z).map (I k) ⊔ J k) := by
  choose N a b using fun k => exists_single (g k) (I k)
  choose A p q using fun k => exists_single (g k + e) (J k)
  choose z h using fun n => exists_general_map (fun k => (W.scalarAct e n (F.deg (g k) n) (F.deg (g k) n + F.deg e n)).comp (f n)) (fun k => (N k n).1 _)
    (fun k => (A k n).1 _) (mul_pos (F.exists_null.choose_spec.2 n) (W.pos n))
  let y := Scalar.of fun n => f n (z n)
  refine ⟨z, fun x k => (((a k).inf ((p k).comap y)).map _).trans (.trans ?_ (((b k).map y).sup (q k)))⟩
  rw [Endo.comap_principal, ← principal_inf, Endo.map_principal, Endo.map_principal, ← principal_sup]
  refine le_of_tendsto_of_tendsto' (tendsto_excess₂ ..) F.exists_null.choose_spec.1 fun n => (div_le_iff₀ (W.pos n)).2 ?_
  change xs _ ((y.endo.push (N k) n).1 _ ⊔ _) ≤ _
  rw [F.deg_add, Scalar.push_apply _ _ rfl, y.push_apply _ rfl]; exact h n (x n) k

theorem exists_general {κ : Type} [Fintype κ] (e) (g : κ → Point) (I J : κ → W.Part) :
    ∃ z : W.Scalar e, ∀ k, exc (g k + e) (span e (I k ⊓ z.endo.comap (J k))) (z.endo.map (I k) ⊔ J k) = 0 :=
  let ⟨z, h⟩ := exists_general_of (fun n => .id (W.scalars e n)) g I J
  ⟨.of z, fun k => (Sits.iSup_le fun x : W.Scalar e => h (fun n => ⟨_, (x.1 n).2, x.2 n⟩) k).eq⟩

theorem exists_cover (g e) (I J : W.Part) {k : ℕ} (h : Part.size (⊤ : W.Part) (g + e) - J.size (g + e) < k * η) : ∃ (s : Finset (W.Scalar e)) (z : W.Scalar e),
    s.card < k ∧ letI C := s.sup (·.endo.map I) ⊔ J; exc g I (z.endo.comap C) ≤ η ∧ Sits (g + e) (span e (I ⊓ z.endo.comap C)) (z.endo.map I ⊔ C) := by
  classical
  by_contra! bad
  have key (m : ℕ) (l : m ≤ k) : ∃ s : Finset (W.Scalar e), s.card ≤ m ∧ m * η ≤ exc (g + e) (s.sup (·.endo.map I)) J := by
    induction m with
    | zero => exact ⟨∅, le_rfl, by simpa using excess_nonneg₃ ..⟩
    | succ m ih =>
      obtain ⟨s, a, b⟩ := ih (by omega)
      obtain ⟨z, c⟩ := exists_general e (fun _ : Unit => g) (fun _ => I) fun _ => s.sup (·.endo.map I) ⊔ J
      refine ⟨insert z s, (s.card_insert_le z).trans (by omega), ?_⟩
      rw [Finset.sup_insert, excess_sup_left₂, z.scalar_excess_map_eq_comap, Nat.cast_succ]
      linarith [lt_of_not_ge fun x => bad s z (by omega) x (c ()).le]
  obtain ⟨s, -, l⟩ := key k le_rfl
  exact h.not_ge (l.trans (sub_le_sub_right (size_mono _ le_top) _))

theorem excess_finsetInf_le_sum₂ {κ : Type*} (s : Finset κ) (g) (I) (J : κ → W.Part) : exc g I (s.inf J) ≤ ∑ k ∈ s, exc g I (J k) := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero_of_le le_top g).le
  | cons _ _ _ h => rw [Finset.inf_cons, Finset.sum_cons]; exact (excess_inf_right_le₂ ..).trans (add_le_add le_rfl h)

end Stage

namespace Family

open Stage

variable (𝒟)

theorem span_mono (e) : Monotone (𝒟.span e) := fun _ _ h => sup_le_sup_right (Stage.span_mono e h) _

theorem span_sup (e I J) : 𝒟.span e (I ⊔ J) = 𝒟.span e I ⊔ 𝒟.span e J := by simp only [span, Stage.span_sup]; exact sup_sup_distrib_right ..

theorem span_bot (e) : 𝒟.span e 𝒟.bot = 𝒟.bot := sup_of_le_right (span_le ..)

theorem kernel_nonneg (g e I J) : 0 ≤ 𝒟.kernel g e I J := le_ciInf fun _ => excess_nonneg₃ ..

theorem kernel_le (g I J) (s : Finset (W.Scalar e)) : 𝒟.kernel g e I J ≤ exc g (J ⊓ s.inf (·.endo.comap (𝒟.span e I))) I :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => excess_nonneg₃ ..⟩ s

theorem eventually_kernel (g e I J) (p : 0 < η) : ∀ᶠ s : Finset (W.Scalar e) in atTop, exc g (J ⊓ s.inf (·.endo.comap (𝒟.span e I))) I ≤ 𝒟.kernel g e I J + η :=
  let ⟨s, h⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (𝒟.kernel g e I J) p)
  (eventually_ge_atTop s).mono fun _ l => (excess_mono₂ (inf_le_inf_left J (Finset.inf_mono l)) (le_refl I) g).trans h.le

theorem exists_le_kernel (g e I J) (p : 0 < η) : ∃ k : ℕ, ∀ ⦃K⦄, K ≤ J → exc g K I ≤ 𝒟.kernel g e I J + η + k * exc (g + e) (𝒟.span e K) (𝒟.span e I) := by
  obtain ⟨s, h⟩ := (𝒟.eventually_kernel g e I J p).exists
  refine ⟨s.card, fun K l => ?_⟩
  have := (excess_finsetInf_le_sum₂ s g K (·.endo.comap (𝒟.span e I))).trans (s.sum_le_card_nsmul _ _ fun z _ =>
    (z.scalar_excess_map_eq_comap ..).ge.trans (excess_mono₂ (I' := 𝒟.span e K) ((map_le_span z K).trans le_sup_left) le_rfl _))
  rw [nsmul_eq_mul] at this
  generalize s.inf (·.endo.comap (𝒟.span e I)) = S at *
  linarith [excess_triangle₃ g K (J ⊓ S) I, excess_inf_right_le₂ g K J S, excess_eq_zero_of_le l g]

variable {𝒟} (fine : 𝒟.IsFine)
include fine

theorem IsFine.map_bot {u : W.Endo e} (op : 𝒟.Op u) : u.map 𝒟.bot ≤ 𝒟.bot := (u.map_principal _).trans_le (Order.Ideal.principal_le_iff.2 (fine.keeps op))

theorem IsFine.span_map {u : W.Endo e} (op : 𝒟.Op u) (t I) : 𝒟.span t (u.map I) = u.map (𝒟.span t I) ⊔ 𝒟.bot := by
  rw [span, span, u.gc.l_sup, u.map_span, sup_assoc, sup_of_le_right (fine.map_bot op)]

theorem Def.exists_kernel (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) (z : e .slow = 0) (p : 0 < η) :
    ∃ K, 𝒟.Def g K ∧ I ≤ K ∧ K ≤ J ∧ exc g K I - 𝒟.kernel g e I J ∈ Set.Icc 0 η ∧ exc (g + e) (𝒟.span e K) (𝒟.span e I) ≤ η := by
  classical
  let K (s : Finset (W.Scalar e)) := J ⊓ s.inf (·.endo.comap (𝒟.span e I))
  have ins x s : K (insert x s) = K s ⊓ x.endo.comap (𝒟.span e I) := by simp only [K, Finset.inf_insert, inf_assoc]; rw [inf_comm (s.inf _)]
  have isDef s : 𝒟.Def g (K s) := by
    induction s using Finset.induction with
    | empty => simpa [K]
    | insert x s _ ih => exact ins x s ▸ ih.inf (.comap z (fine.scalar x) h.has (h.span fine z))
  have le s : I ≤ K s := le_inf l (Finset.le_inf fun x _ => x.endo.gc.le_u ((map_le_span x I).trans le_sup_left))
  obtain ⟨s, near⟩ := eventually_atTop.1 (𝒟.eventually_kernel g e I J p)
  obtain ⟨x, gen⟩ := exists_general e (fun _ : Unit => g) (fun _ => K s) fun _ => 𝒟.span e I
  have a : exc g (K s) I ≤ _ := near s le_rfl
  have b : _ ≤ exc g (K (insert x s)) I := 𝒟.kernel_le g I J _
  refine ⟨_, isDef (insert x s), le _, inf_le_left, ⟨sub_nonneg.2 b, sub_le_iff_le_add'.2 (near _ (s.subset_insert x))⟩, ?_⟩
  have c : Sits (g + e) (𝒟.span e (K (insert x s))) (x.endo.map (K s) ⊔ 𝒟.span e I) := .sup_le (ins x s ▸ (gen ()).le) (.of_le (le_sup_of_le_right le_sup_right))
  refine (c.excess_le_excess₂ (.of_le le_rfl)).trans ?_
  rw [excess_eq_size_sub_size_of_le (le _)] at a b
  rw [excess_sup_self₂, x.scalar_excess_map_eq_comap, excess_eq_size_sub_size_inf, ← ins]; linarith

end Family

end FormsAsCovers.Summit.Products.Lat
