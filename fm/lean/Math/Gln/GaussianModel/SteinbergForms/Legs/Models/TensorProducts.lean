import Gln.GaussianModel.SteinbergForms.Legs.Models.LiouvilleInequality
import Gln.GaussianModel.SteinbergForms.Theta.TensorProduct

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Motives Maass Filter Topology Set
open SteinbergForms.Theta (Config)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α α' β : Type} [Finite α] [Finite α'] [Fintype β] {B B' A A' : Type*}

theorem Reduces.mono {x : B → Config L α} {x' : B' → Config L α} {size R} (h : Reduces W x x' size R) (f : A → B) (f' : A' → B') {k : ℝ} (p : 0 < k)
    {size' : A → ℝ} {R' : A → A' → Prime → ℝ → Prop} (e : ∀ a, size (f a) = k * size' a) (r : ∀ a a' P s, R' a a' P s → R (f a) (f' a') P (k * s))
    (z : ∀ a, 0 ≤ size' a := by intro; positivity) : Reduces W (x ∘ f) (x' ∘ f') size' R' := fun ε pos => by
  obtain ⟨C, h, q, m⟩ := h ε pos
  refine ⟨max C (C * k), h * k, by positivity, fun a => (m (f a)).imp fun I ⟨b, c, l, s⟩ => ⟨b, c, l.mono ?_, fun a' P t u v => ?_⟩⟩
  · rw [e, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (z a)
  · rw [mul_assoc h]; exact s _ _ _ (r _ _ _ _ u) ((le_max_left ..).trans v)

theorem IsPoint.translate {x : GalQ → ℝ → Config L α} (h : IsPoint W x) (g : GalQ) (s : ℝ) : IsPoint W fun γ t => x (γ * g) (s + t) where
  level := (((by fun_prop : Continuous fun u => g⁻¹ * u * g).tendsto' 1 1 (by simp)).eventually h.level).mono fun u k γ t => by
    simpa [mul_assoc] using k (γ * g) (s + t)
  continuous ε e := (h.continuous ε e).mono fun u k γ t => add_assoc s t u ▸ k _ _
  up := h.up.mono (fun b : _ × _ => (b.1 * g, s + b.2)) (fun b : _ × _ => (b.1 * g, s + b.2)) s.exp_pos (fun _ => Real.exp_add ..) (by
    simp +contextual [Real.exp_add, add_assoc])
  down := h.down.mono (fun b : _ × _ => (b.1 * g, s + b.2)) (fun b : _ × _ => (b.1 * g, s + b.2)) s.exp_pos (fun _ => Real.exp_add ..) (by
    simp +contextual [Real.exp_add, add_assoc])

theorem exists_separate {S T : β → Set Site} (s : ∀ b, (S b).Countable) (t : ∀ b, (T b).Countable) (d : Pairwise fun a b => Disjoint (S a) (S b)) :
    ∃ k : β → Equiv.Perm Site, (∀ b, ∀ x ∈ S b, k b x = x) ∧ Pairwise fun a b => Disjoint (k a '' T a) (k b '' T b) := by
  classical
  suffices ∀ I : Finset β, ∃ k : β → Equiv.Perm Site, (∀ b, ∀ x ∈ S b, k b x = x) ∧
      ∀ a ∈ I, ∀ b ≠ a, Disjoint (k a '' T a) (S b) ∧ (b ∈ I → Disjoint (k a '' T a) (k b '' T b)) from
    (this .univ).imp fun k h => ⟨h.1, fun a b n => (h.2 a (by simp) b n.symm).2 (by simp)⟩
  intro I
  induction I using Finset.induction with
  | empty => exact ⟨1, by simp⟩
  | insert c I n ih =>
    obtain ⟨k, f, h⟩ := ih
    obtain ⟨g, fix, e⟩ := exists_perm_disjoint (A := (⋃ b ≠ c, S b) ∪ ⋃ b ∈ I, k b '' T b) (s c) (t c)
      (by simp [s, (t _).image]) (by simpa using ⟨fun b n => d n, fun b m => (h b m c (by grind)).1⟩)
    simp only [disjoint_union_left, disjoint_iUnion_left] at e
    refine ⟨Function.update k c g, by grind, fun a m b z => ?_⟩
    by_cases x : a = c <;> by_cases y : b = c <;> simp_all [disjoint_comm (a := g '' T c)]

theorem Congruent.perm {ι : Type} [Finite ι] {X Y : L.Sub ι} {P Δ} (h : Congruent W P Δ X Y) (g) : Congruent W P Δ (perm g X) (perm g Y) :=
  ⟨Invariant.bdl_perm g h.1, Invariant.bdl_perm g h.2.1, by
    simpa only [distAt, lenAt, ← Lax.map_prod, ← Hom.map_map, Invariant.vol_perm, Emb.rk_eq] using h.2.2⟩

theorem Congruent.mono {ι : Type} [Finite ι] {X Y : L.Sub ι} {P : Prime} {a b s : ℝ} (h : Congruent W P (b * s * Real.log P.p) X Y) (p : 0 < a) (l : a ≤ b)
    (q : 0 < s) : Congruent W P (a * s * Real.log P.p) X Y := by
  refine ⟨h.1, h.2.1, h.2.2.imp fun n => le_trans ?_⟩
  have := Integers.log_prime_pos P.p
  exact distAt_smul_mono _ _ (W.splitting.part_nonneg _ _) (by positivity) (by gcongr)

theorem Reduces.comap {x : B → Config L α} {x' : B' → Config L α} {size R} (h : Reduces W x x' size R) (p : α' → α) :
    Reduces W (fun b => (x b).comap p) (fun b => (x' b).comap p) size R := fun ε e => (h ε e).imp fun _ => .imp fun _ => .imp_right fun h b =>
  let ⟨I, a, c, l, s⟩ := h b
  ⟨I.comap p, a.comap p, c.comap p, fun _ => l _, fun b' P t r q => let ⟨J, a, c⟩ := s b' P t r q; ⟨J.comap p, a.comap p, fun _ => c _⟩⟩

def Model.join (I : β → Model L α) : Model L (β × α) := ⟨⋃ b, (I b).sites, countable_iUnion fun b => (I b).countable, fun a => (I a.1).graph a.2,
  fun a => On.mono ((I a.1).on a.2) (subset_iUnion (fun b => (I b).sites) a.1)⟩

omit [Finite α] in
theorem Model.join_equiv {I : β → Model L α} {g : β → Equiv.Perm Site} (h : Config.Apart fun b => (I b).config.move (g b)) :
    (join fun b => (I b).move (g b)).config.Equiv (.tensor fun b => (I b).config) := by
  have := h.equiv_tensor; simp only [← config_move] at this; exact this

variable [IsRich L]

theorem Reduces.tensor {x : β → B → Config L α} {x' : β → B' → Config L α} {size R} (h : ∀ b, Reduces W (x b) (x' b) size R)
    (o : ∀ a b P s, R a b P s → 0 < s) (z : ∀ a, 0 ≤ size a := by intro; positivity) : Reduces W (fun i => .tensor (x · i)) (fun i => .tensor (x' · i)) size R := fun ε e => by
  obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (Fintype.card β)
  choose C η pos I lo hi ht spec using fun b => h b δ p
  obtain ⟨K, large⟩ := (eventually_all.2 fun b => eventually_ge_atTop (C b)).exists
  obtain ⟨h, small, q⟩ := ((eventually_all.2 fun b => (eventually_le_nhds (pos b)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  refine ⟨K, h, q, fun i => ?_⟩
  obtain ⟨g, apart, -⟩ := Config.exists_apart (fun b => (I b i).config) countable_empty
  have same := Model.join_equiv apart
  refine ⟨_, ((same.below id).trans (.tensor (lo · i))).mono (by simpa using l.le), ((Config.Below.tensor (hi · i)).trans (same.symm.below id)).mono (by simpa using l.le),
    fun a => (((ht a.1 i).mono (mul_le_mul_of_nonneg_right (large _) (z i))).move _) a.2, fun i' P s r k => ?_⟩
  choose J below cong using fun b => spec b i i' P s r ((large b).trans k)
  obtain ⟨k, fix, d⟩ := exists_separate (fun b => ((I b i).move (g b)).countable) (fun b => ((J b).move (g b)).countable) apart
  have same := Model.join_equiv (I := J) (g := k * g) fun a b n => by simpa [image_image] using d n
  refine ⟨_, ((Config.Below.tensor below).trans (same.symm.below id)).mono (by simpa using l.le), fun ⟨b, a⟩ => ?_⟩
  obtain ⟨T, sub, -, e⟩ := ((I b i).move (g b)).on a
  have := (cong b a).perm (k b * g b)
  rw [perm_mul _ _ ((I b i).graph a), ← Model.move_graph (I b i), e _ fun s m => fix b s (sub m)] at this
  exact this.mono q (small b) (o _ _ _ _ r)

theorem IsPoint.tensor {x : β → GalQ → ℝ → Config L α} (h : ∀ b, IsPoint W (x b)) (p : α' → β × α) : IsPoint W fun γ t => (Config.tensor (x · γ t)).comap p where
  level := (eventually_all.2 fun b => (h b).level).mono fun _ k γ t => by simpa using (Config.Below.tensor (k · γ t)).comap p
  continuous ε e :=
    let ⟨δ, q, l⟩ := exists_pos_mul_lt e (Fintype.card β)
    (eventually_all.2 fun b => (h b).continuous δ q).mono fun _ k γ t => ((Config.Below.tensor (k · γ t)).comap p).mono (by simpa using l.le)
  up := (Reduces.tensor (fun b => (h b).up) fun _ _ _ _ r => r.2.2 ▸ Real.exp_pos _).comap p
  down := (Reduces.tensor (fun b => (h b).down) fun _ _ _ _ r => r.2.2 ▸ Real.exp_pos _).comap p

end SteinbergForms.Legs
