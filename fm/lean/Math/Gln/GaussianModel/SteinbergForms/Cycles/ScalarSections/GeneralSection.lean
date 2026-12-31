import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.Defs
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section

namespace SteinbergForms

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Function

variable {Ω : Lin} {I ι κ : Type} [Finite ι] [Finite κ]

namespace Cube

theorem sum_mem (C : Class Ω) {A : ι → Ω.Sub Unit} (h : ∀ a, C (A a)) : C (sum A) := C.inter fun a => C.comap (h a)

@[gcongr] theorem sum_mono {A B : ι → Ω.Sub Unit} (h : ∀ a, A a ≤ B a) : sum A ≤ sum B := fun _ m => mem_sum.2 fun a => h a (mem_sum.1 m a)

theorem sum_inf (A B : ι → Ω.Sub Unit) : sum A ⊓ sum B = sum fun a => A a ⊓ B a := by ext; simp [forall_and]

open Classical in
@[simp] theorem mask_app (q : ι → Prop) (v : ι → Ω.M) : (mask q).app v = fun a => if q a then v a else 0 := by simp [mask]

theorem mem_comap_mask {q : ι → Prop} {G : Ω.Sub Unit} {v} : v ∈ (G.pow ι).comap (mask q) ↔ ∀ a, q a → (fun _ => v a) ∈ G := by
  simp only [Lin.Sub.mem_comap, mask_app, Lin.Sub.mem_pow]
  exact forall_congr' fun a => by by_cases h : q a <;> simp [h]

def cond (x : I → Ω.Sub Unit) (p : ι → Finset I) : Ω.Sub ι := sum fun a => (p a).inf x

variable {x y : I → Ω.Sub Unit} {p : ι → Finset I}

@[simp] theorem mem_cond {v} : v ∈ cond x p ↔ ∀ a, ∀ i ∈ p a, (fun _ => v a) ∈ x i := by simp [cond]

theorem cond_mem (C : Class Ω) (h : ∀ a, ∀ i ∈ p a, C (x i)) : C (cond x p) := sum_mem C fun a => C.finsetInf (h a)

theorem cond_congr (h : ∀ a, ∀ i ∈ p a, x i = y i) : cond x p = cond y p := congrArg sum (funext fun a => inf_congr rfl (h a))

theorem cond_erase [DecidableEq I] (x : I → Ω.Sub Unit) (p : ι → Finset I) (i) :
    cond x p = cond x (fun a => (p a).erase i) ⊓ ((x i).pow ι).comap (mask (i ∈ p ·)) := by
  ext; simp only [Lin.Sub.mem_inf, mem_cond, mem_comap_mask]; grind

end Cube

namespace Scalar
open SteinbergForms.Cube (mask)

theorem pow_le_comap (N : Ω.Sub Unit) (f : Mat ι κ) : N.pow ι ≤ (N.pow κ).comap f := fun v m => Lin.Sub.mem_pow.2 fun k => by
  have : (fun _ : Unit => f.app v k) = (f.row k).sum fun i n => n • fun _ : Unit => v i := by
    ext; simp [Mat.app, Finsupp.linearCombination_apply, Finsupp.sum]
  exact this ▸ sum_mem fun i _ => zsmul_mem (Lin.Sub.mem_pow.1 m i) _

theorem exists_pairwise_disjoint [Finite I] {p : I → Set Site → Prop} (h : ∀ i (R : Set Site), R.Countable → ∃ Q, Q.Countable ∧ Disjoint R Q ∧ p i Q) :
    ∃ Q : I → Set Site, Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧ ∀ i, p i (Q i) := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∃ Q : I → Set Site, (∀ i, (Q i).Countable) ∧ Pairwise (fun i j => Disjoint (Q i) (Q j)) ∧ ∀ i ∈ s, p i (Q i) from
    (this univ).imp fun _ h => by simpa using h.2
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => ∅, by simp [Pairwise]⟩
  | insert i s _ ih =>
    obtain ⟨Q, c, d, k⟩ := ih
    obtain ⟨A, a, b, e⟩ := h i _ (Set.countable_iUnion c)
    rw [Set.disjoint_iUnion_left] at b
    refine ⟨update Q i A, by grind, fun j l n => ?_, by grind⟩
    have := d n; have := (b l).symm; grind

variable [Tensor Ω]

theorem rk_inf_comap (K : Ω.Sub ι) (Y : Ω.Sub κ) (f : Mat ι κ) : rk (K ⊓ Y.comap f) = rk (K ⊓ ker f) + rk (K.map f ⊓ Y) := by
  rw [← rk_exact f, map_inf_comap, inf_assoc, inf_of_le_right (Lin.Sub.comap_mono f bot_le)]

variable [Complete Ω] {S Q Q' : Set Site} {N G G' : Ω.Sub Unit} {ε : ℝ} {C : Class Ω} {K K' W : Ω.Sub ι}

theorem exists_crowd (h : IsHall S Q N G ε C) (e : 0 ≤ ε) (w : On (S ∪ Q)ᶜ W) (f : Mat ι κ) (l : K ≤ W ⊓ (N.pow κ).comap f) (c : C K') :
    ∃ Z : Ω.Sub κ, (∀ U, On U K → On (U \ S) Z) ∧
      rk (K ⊓ (G.pow κ).comap f) + (rk N - rk G) * rk Z ≤ rk (K ⊓ Z.comap f) + ε * rk W + dist K K' := by
  refine ⟨Hall.crowd S (rk N - rk G) (K.map f), fun U o => Hall.crowd_on (Class.map _ o), ?_⟩
  have w' : On (S ∪ Q)ᶜ (W.map f) := Class.map _ w
  have a : K.map f ≤ W.map f := Lin.Sub.map_mono f (l.trans inf_le_left)
  have b : K.map f ≤ N.pow κ := map_le_iff.2 (l.trans inf_le_right)
  have k := h.near w' (C.map (f := f) c) (K.map f)
  rw [hallRank_eq h.on_base (On.mono w' (by simp)) (rk_mono h.le), inf_of_le_right (le_inf a b), Hall.surplus, excess_eq_rank_sub_rank_inf₂, inf_right_comm, inf_of_le_right a,
    rk_inf_pow (On.indep_compl h.on_sites w').symm] at k
  rw [rk_inf_comap, rk_inf_comap K (Hall.crowd ..)]
  linarith [dist_map_le f K K', mul_le_mul_of_nonneg_left (rk_map_le f W) e]

theorem hall_le_of_comap (h : IsHall S Q N G ε C) (e : 0 ≤ ε) (w : On (S ∪ Q)ᶜ W) (f : Mat ι κ) (l : K ≤ W ⊓ (N.pow κ).comap f) (c : C K') (le : G' ≤ N)
    (o : On (S ∪ Q') G') (r : rk G' = rk G) (k : On Q'ᶜ K) : rk (K ⊓ (G.pow κ).comap f) ≤ rk (K ⊓ (G'.pow κ).comap f) + ε * rk W + dist K K' := by
  obtain ⟨Z, z, b⟩ := exists_crowd h e w f l c
  have z := z _ k
  have n := h.on_base
  have := (excess_mono₃ (a := K ⊓ Z.comap f) (c := (Z ⊓ N.pow κ).comap f) (fun v m => ⟨m.2, (l m.1).2⟩)
    (Lin.Sub.comap_mono f (inf_le_right : Z ⊓ G'.pow κ ≤ _))).trans (excess_comap_le₄ ..)
  rw [exc_inf_pow_eq_rk_mul (by sites) (by sites), excess_of_ge₂ le, excess_eq_rank_sub_rank_inf₂, r] at this
  linarith [rk_mono (inf_le_inf_right ((G'.pow κ).comap f) (inf_le_left : K ⊓ Z.comap f ≤ K))]

omit [Complete Ω] in
theorem Crowds.mono {δ} (h : Crowds S Q N G ε K) (a : Q ⊆ Q') (b : ε ≤ δ) : Crowds S Q' N G δ K := fun _ o q l =>
  (h (On.mono o (by gcongr)) q l).imp fun _ => .imp_right (·.trans (by gcongr))

theorem Crowds.le (h : Crowds S Q N G ε K) {X} (x : On (S ∪ Q)ᶜ X) (q) (l : K ⊓ X ≤ (N.pow ι).comap (mask q)) (n : On S N) (le : G' ≤ N) (o : On (S ∪ Q') G')
    (r : rk G' = rk G) (k : On Q'ᶜ (K ⊓ X)) : rk (K ⊓ X ⊓ (G.pow ι).comap (mask q)) ≤ rk (K ⊓ X ⊓ (G'.pow ι).comap (mask q)) + ε := by
  obtain ⟨Z, z, b⟩ := h x q l
  have z := z _ k; clear x; generalize K ⊓ X = K, mask q = f at l b ⊢
  have := (excess_mono₃ (a := K ⊓ Z.comap f) (c := (Z ⊓ N.pow ι).comap f) (fun v m => ⟨m.2, l m.1⟩)
    (Lin.Sub.comap_mono f (inf_le_right : Z ⊓ G'.pow ι ≤ _))).trans (excess_comap_le₄ ..)
  rw [exc_inf_pow_eq_rk_mul (by sites) (by sites), excess_of_ge₂ le, excess_eq_rank_sub_rank_inf₂, r] at this
  linarith [rk_mono (inf_le_inf_right ((G'.pow ι).comap f) (inf_le_left : K ⊓ Z.comap f ≤ K))]

structure Serves (k : SubField Ω) (S Q : Set Site) (N G : Ω.Sub Unit) (r ε : ℝ) (s : Finset (Tests k)) : Prop where
  const : k G
  on_sub : On (S ∪ Q) G
  le : G ≤ N
  rk_eq : rk G = r
  crowds : ∀ J ∈ s, Crowds S Q N G ε J.sub

theorem exists_serves {k : SubField Ω} {R : Set Site} {r} (rich : k.Rich) (c : S.Countable) (cR : R.Countable) (n : k N) (o : On S N) (lo : 0 ≤ r) (hi : r ≤ rk N)
    (e : 0 < ε) (s) : ∃ Q G, Q.Countable ∧ Disjoint R Q ∧ Serves k S Q N G r ε s := by
  obtain ⟨δ, p, small⟩ := (s.eventually_all.2 fun J _ => ((continuous_const_mul (Nat.card J.ι + 1 : ℝ)).tendsto' 0 0 (mul_zero _)).eventually_le_const e).exists_gt
  obtain ⟨Q, G, C, a, b, d, H, j⟩ := exists_isHall (J := (s.equivFin.symm · |>.1.sub)) rich c cR n o lo hi p fun _ => le_baseConstantPart (Tests.const _)
  refine ⟨Q, G, H.countable, d, a, H.on_sites, H.le, b, fun J m X x q l => ?_⟩
  obtain ⟨-, J', c, d⟩ := s.equivFin.symm.surjective.forall (p := fun J => On Qᶜ J.1.sub ∧ ∃ J', C J' ∧ dist J.1.sub J' < δ) |>.2 j ⟨J, m⟩
  refine (exists_crowd (W := ⊤) H p.le (Class.top _) (mask q) (le_inf le_top l) (C.inf c (H.off x))).imp fun Z => .imp_right fun h => ?_
  rw [rk_top] at h; linarith [dist_inf_inf J.sub X J' X, dist_self X, small J m]

theorem exists_flag {k : SubField Ω} {R : Set Site} {r r'} (rich : k.Rich) (c : S.Countable) (cR : R.Countable) (n : k N) (o : On S N) (lo : 0 ≤ r) (le : r ≤ r')
    (hi : r' ≤ rk N) (e : 0 < ε) (s) : ∃ Q, Q.Countable ∧ Disjoint R Q ∧ ∃ G G', G ≤ G' ∧ Serves k S Q N G r ε s ∧ Serves k S Q N G' r' ε s := by
  classical
  have (J : Tests k) := Fintype.ofFinite J.ι
  obtain ⟨Q, G', q, d, a⟩ := exists_serves rich c cR n o (lo.trans le) hi (half_pos e) s
  obtain ⟨Q', G, q', d', b⟩ := exists_serves rich (c.union q) cR a.const a.on_sub lo (le.trans a.rk_eq.ge) (half_pos e)
    (s.biUnion fun J => .image (fun q => ⟨J.ι, J.sub ⊓ (G'.pow _).comap (mask q), k.inf J.const (k.comap (k.pow a.const))⟩) .univ)
  refine ⟨_, q.union q', d.union_right d', G, G', b.le, ⟨b.const, Set.union_assoc .. ▸ b.on_sub, b.le.trans a.le, b.rk_eq, fun J m X x p l => ?_⟩,
    { a with on_sub := On.mono a.on_sub (by gcongr; simp), crowds J m := (a.crowds J m).mono (by simp) (by linarith) }⟩
  obtain ⟨Z, z, u⟩ := b.crowds _ (Finset.mem_biUnion.2 ⟨J, m, Finset.mem_image_of_mem _ (Finset.mem_univ p)⟩) (X := X) (by rwa [Set.union_assoc]) p (inf_le_of_left_le inf_le_right)
  dsimp only at Z z u; rw [inf_right_comm _ _ X] at z u
  obtain ⟨Z', z', v⟩ := a.crowds J m (X := X ⊓ Z.comap (mask p)) (Class.inf _ (by sites) (Class.comap _ (On.mono (z _ (on_univ _)) fun _ m => m.2))) p
    ((inf_le_inf_left _ inf_le_left).trans l)
  rw [← inf_assoc] at z' v
  refine ⟨Z ⊓ Z', fun U w => ?_, ?_⟩
  · have y : On (U \ S) Z := On.mono (z _ (Class.inf _ (On.inl w) (Class.comap _ (Class.pow _ (On.inr a.on_sub))))) (by grind)
    exact Class.inf _ y (z' U (Class.inf _ w (Class.comap _ (On.mono y Set.sdiff_subset))))
  rw [inf_assoc (J.sub ⊓ X), inf_eq_right.2 (by gcongr; exact b.le : (G.pow J.ι).comap (mask p) ≤ (G'.pow _).comap (mask p))] at u
  rw [inf_right_comm (J.sub ⊓ X)] at v; rw [Lin.Sub.comap_inf, ← inf_assoc]
  nlinarith [rk_mono (inf_le_left : Z ⊓ Z' ≤ Z), rk_mono (inf_le_right : Z ⊓ Z' ≤ Z'), rk_mono a.le, rk_mono b.le]

theorem hall_le (h : IsHall S Q N G ε C) (e : 0 ≤ ε) (w : On (S ∪ Q)ᶜ W) (l : K ≤ W ⊓ N.pow ι) (c : C K') (f : Mat ι κ) (le : G' ≤ N)
    (o : On (S ∪ Q') G') (r : rk G' = rk G) (k : On Q'ᶜ K) : rk (K ⊓ (G.pow κ).comap f) ≤ rk (K ⊓ (G'.pow κ).comap f) + ε * rk W + dist K K' :=
  hall_le_of_comap h e w f (l.trans (inf_le_inf_left _ (pow_le_comap N f))) c le o r k

structure Room (U : I → Set Site) (N : I → Ω.Sub Unit) : Prop where
  countable (i) : (U i).Countable
  disjoint : Pairwise fun i j => Disjoint (U i) (U j)
  on_space (i) : On (U i) (N i)

end Scalar

namespace Choice

open Scalar SteinbergForms.Cube

variable [Tensor Ω] {U : I → Set Site} {N : I → Ω.Sub Unit} {r : I → ℝ} {k : SubField Ω} {R : Set Site} {J : Ω.Sub ι} {ε : ℝ}

theorem off (x : Choice U N r) (h : Room U N) {i j} (n : j ≠ i) : On (U i ∪ x.spare i)ᶜ (x.sub j) := On.compl (x.on_sub j) <| by
  simp [h.disjoint n.symm, x.disjoint n.symm, x.fresh, (x.fresh j i).symm]

theorem eventually_const : ∀ᶠ x : Choice U N r in general k, ∀ i, k (x.sub i) := mem_inf_of_left (mem_inf_of_left (mem_principal_self _))

theorem eventually_fresh (c : R.Countable) : ∀ᶠ x : Choice U N r in general k, ∀ i, Disjoint R (x.spare i) :=
  mem_inf_of_left (mem_inf_of_right (mem_iInf_of_mem ⟨R, c⟩ (mem_principal_self _)))

theorem eventually_hall (c : k J) (e : 0 < ε) : ∀ᶠ x : Choice U N r in general k, ∀ i, Crowds (U i) (x.spare i) (N i) (x.sub i) ε J :=
  mem_inf_of_right (mem_iInf_of_mem ⟨ι, J, c⟩ (mem_iInf_of_mem ⟨ε, e⟩ (mem_principal_self _)))

variable [Complete Ω] [Finite I] (h : Room U N)
include h

theorem exists_flags {r'} (rich : k.Rich) (c : ∀ i, k (N i)) (lo : 0 ≤ r) (le : r ≤ r') (hi : ∀ i, r' i ≤ rk (N i)) {p : Choice U N r → Prop} {q : Choice U N r' → Prop}
    (a : ∀ᶠ x in general k, p x) (b : ∀ᶠ y in general k, q y) : ∃ x y, p x ∧ q y ∧ x.sub ≤ y.sub ∧ x.spare = y.spare := by
  classical
  let A {r} (s : Finset {R : Set Site // R.Countable} × Finset (Tests k) × ℕ) (x : Choice U N r) := ∀ i, k (x.sub i) ∧
    (∀ R ∈ s.1, Disjoint R.1 (x.spare i)) ∧ ∀ J ∈ s.2.1, Crowds (U i) (x.spare i) (N i) (x.sub i) (1 / (s.2.2 + 1)) J.sub
  have ex (s) : ∃ (x : Choice U N r) (y : Choice U N r'), A s x ∧ A s y ∧ x.sub ≤ y.sub ∧ x.spare = y.spare := by
    obtain ⟨Q, d, q⟩ := exists_pairwise_disjoint (p := fun i Q => Q.Countable ∧ ((∀ j, Disjoint (U j) Q) ∧ ∀ R ∈ s.1, Disjoint R.1 Q) ∧ ∃ G G', G ≤ G' ∧
        Serves k (U i) Q (N i) G (r i) (1 / (s.2.2 + 1)) s.2.1 ∧ Serves k (U i) Q (N i) G' (r' i) (1 / (s.2.2 + 1)) s.2.1) fun i R cR => by
      obtain ⟨Q, c, d, H⟩ := exists_flag rich (h.countable i) (cR.union ((Set.countable_iUnion h.countable).union (s.1.countable_toSet.biUnion fun R _ => R.2)))
        (c i) (h.on_space i) (lo i) (le i) (hi i) (Nat.one_div_pos_of_nat (n := s.2.2)) s.2.1
      simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
      exact ⟨Q, c, d.1, c, d.2, H⟩
    choose c f G G' l u v using q
    exact ⟨⟨G, Q, c, fun i j => (f j).1 i, d, (u · |>.on_sub), (u · |>.le), (u · |>.rk_eq)⟩, ⟨G', Q, c, fun i j => (f j).1 i, d, (v · |>.on_sub), (v · |>.le), (v · |>.rk_eq)⟩,
      fun i => ⟨(u i).const, (f i).2, (u i).crowds⟩, fun i => ⟨(v i).const, (f i).2, (v i).crowds⟩, l, rfl⟩
  choose x y m n l using ex
  suffices t : ∀ {r} {x : _ → Choice U N r}, (∀ s, A s (x s)) → Tendsto x atTop (general k) from
    have ⟨s, a, b⟩ := (((t m).eventually a).and ((t n).eventually b)).exists; ⟨_, _, a, b, l s⟩
  intro r x m
  simp only [general, tendsto_inf, tendsto_iInf, tendsto_principal]
  refine ⟨⟨.of_forall fun s i => (m s i).1, fun R => (eventually_ge_atTop ({R}, ∅, 0)).mono fun s l i => (m s i).2.1 R (l.1 (by simp))⟩, fun J ε => ?_⟩
  obtain ⟨n, e⟩ := exists_nat_one_div_lt (Set.mem_Ioi.1 ε.2)
  exact (eventually_ge_atTop (∅, {J}, n)).mono fun s l i => ((m s i).2.2 J (l.2.1 (by simp))).mono le_rfl ((Nat.one_div_le_one_div l.2.2).trans e.le)

theorem general_neBot (rich : k.Rich) (c : ∀ i, k (N i)) (lo : 0 ≤ r) (hi : ∀ i, r i ≤ rk (N i)) : (general k : Filter (Choice U N r)).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun s m => have ⟨x, _, a, _⟩ := exists_flags h rich c lo le_rfl hi (p := (· ∈ s)) (q := (· ∈ s)) m m; ⟨x, a⟩

theorem eventually_meet_le_of_cond {p} (c : k J) (l : J ≤ cond N p) (y : Choice U N r) (o : ∀ i, On (y.spare i)ᶜ J) (e : 0 < ε) :
    ∀ᶠ x : Choice U N r in general k, x.meet J p ≤ y.meet J p + ε := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, ∀ᶠ x : Choice U N r in general k, rk (J ⊓ cond (s.piecewise x.sub y.sub) p) ≤ y.meet J p + ε by
    simpa only [piecewise_univ] using! this univ
  intro s
  induction s using Finset.induction generalizing ε with
  | empty => exact .of_forall fun _ => by rw [piecewise_empty]; exact le_add_of_nonneg_right e.le
  | insert i s n ih =>
    filter_upwards [ih (half_pos e), eventually_hall c (half_pos e), eventually_fresh (Set.countable_iUnion y.countable)] with x ih H f
    simp only [Set.disjoint_iUnion_left] at f
    rw [cond_erase _ p i, ← inf_assoc] at ih ⊢
    rw [cond_congr (y := s.piecewise x.sub y.sub) fun _ j m => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase m), piecewise_insert_self]
    rw [piecewise_eq_of_notMem _ _ _ n] at ih
    have a : On (U i ∪ x.spare i ∪ y.spare i)ᶜ (cond (s.piecewise x.sub y.sub) fun a => (p a).erase i) := cond_mem _ fun _ j m => by
      have a := x.off h (ne_of_mem_erase m); have b := y.off h (ne_of_mem_erase m)
      unfold piecewise; split
      · sites [x.on_sub j, y.fresh j i, f j i]
      · sites [y.on_sub j, x.fresh j i, f i j]
    generalize (cond (s.piecewise x.sub y.sub) fun a => (p a).erase i) = X at a ih
    linarith [(H i).le (X := X) (by sites) (i ∈ p ·) (inf_le_of_left_le (l.trans ((cond_erase N p i).trans_le inf_le_right))) (h.on_space i)
      (y.le i) (y.on_sub i) (by rw [x.rk_sub, y.rk_sub]) (by sites [o i])]

theorem eventually_meet_le (c : k J) (l : ∀ i, J ≤ (N i).pow ι) (y : Choice U N r) (o : ∀ i, On (y.spare i)ᶜ J) (p) (e : 0 < ε) :
    ∀ᶠ x : Choice U N r in general k, x.meet J p ≤ y.meet J p + ε :=
  eventually_meet_le_of_cond h c (fun _ m => mem_cond.2 fun a i _ => Lin.Sub.mem_pow.1 (l i m) a) y o e

end Choice

end SteinbergForms
