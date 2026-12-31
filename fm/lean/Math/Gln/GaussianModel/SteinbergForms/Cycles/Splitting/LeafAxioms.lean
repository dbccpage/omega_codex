import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.LeavesInForest
import Gln.GaussianModel.SteinbergForms.Variety.Copies

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset SteinbergForms.Frame
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P I J κ V E : Type} [MulAction G P] [Fintype I] [Fintype J] [Fintype κ] [Fintype V]
  [Fintype E] [LinearOrder J] {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {ε : ℝ} {L : Leaves Ω G P I κ}
  {W : Forest G V E} {T : V → Frame Ω G P} {mark : κ → V} {s t : Finset I} {c : I}
set_option linter.unusedSectionVars false

theorem defect_le_coh (A B : Finset J → Ω.Sub Unit) (c) :
    exc (A (univ.erase c) ⊓ cut A B univ (univ.erase c)) (cut A B (univ.erase c) (univ.erase c)) ≤ Cube.coh A B (Fintype.card J - 1) := by
  let sign (i : J) : ℤ := (-1) ^ #{j | j < i}
  let f : Ω.Map (Finset J) Unit := sign c • .ofMat (.pull fun _ => univ.erase c)
  have ef (v) : f v = sign c • fun _ => v (univ.erase c) := by simp [f, -zsmul_eq_mul]
  have one {i y} (m : y ∈ A (univ.erase i)) : ∃ v ∈ Cube.part A (Fintype.card J - 1), (fun _ => (Cube.d J).app v univ) = y ∧ f v = if c = i then y else 0 := by
    refine ⟨Pi.single (univ.erase i) (sign i • y ()), Cube.mem_sum.2 fun s => by by_cases e : s = univ.erase i <;> simp [e, zsmul_mem m, ← Pi.smul_def], ?_, ?_⟩
    · simp [cube_app, Pi.single_apply, erase_inj, sign, smul_smul, ← mul_pow]
    · ext; by_cases e : c = i <;> simp [ef, erase_inj, e, sign, smul_smul, ← mul_pow]
  refine le_trans (excess_mono₃ (fun y h => ?_) (Lin.Map.image_le_iff.2 (sup_le (fun v h => ?_) ?_))) (f.excess_image_le₄ ..)
  · obtain ⟨z, i, j⟩ := mem_sup_iff.1 h.2
    obtain ⟨w, k, e⟩ := Lin.Sub.mem_map.1 <| mem_of (B := (Cube.part A (Fintype.card J - 1) ⊓ f.ker).map (.comp (.pull fun _ => univ) (Cube.d J))) i <|
      Finset.sup_le fun i m y l => have ⟨v, a, b, c⟩ := one l; Lin.Sub.mem_map.2 ⟨v, ⟨a, by simpa [(ne_of_mem_erase m).symm] using c⟩, by simpa using b⟩
    obtain ⟨v, a, b, d⟩ := one h.1
    have part := sub_mem a k.1
    refine Lin.Map.mem_image.2 ⟨v - w, ⟨part, Lin.Sub.mem_comap.2 (Cube.mem_sum.2 fun s => ?_)⟩, by simpa [d] using k.2⟩
    by_cases n : s = univ
    · subst n b e; exact mem_of_eq j (by ext; simp)
    have := (card_lt_iff_ne_univ s).2 n
    exact Along.apply_mem (cube J).along fun t e => mem_of (Cube.mem_sum.1 part t) (by rw [ite_eq_right (by simp at e; omega)]; exact bot_le)
  · rw [Lin.Map.mem_preimage, ef]; exact zsmul_mem (inl (Cube.mem_sum.1 h _)) _
  rintro _ ⟨v, h, rfl⟩
  rw [Lin.Map.mem_preimage, ef]
  exact zsmul_mem (inr (Along.apply_mem cube_along' fun _ ⟨i, m, e⟩ => mem_of (Cube.mem_sum.1 h _) (le_sup_of_le m (by rw [e])))) _

variable [DecidableEq I]

def defect (A B : Finset I → Ω.Sub Unit) (s t : Finset I) (c : I) : ℝ := exc (A s ⊓ cut A B (insert c s) t) (cut A B s t)

theorem excess_cut_insert {A B : Finset I → Ω.Sub Unit} (a : ∀ s t, s ⊆ t → A s ≤ A t ⊔ B t) (b : Monotone B) (n : c ∉ s) :
    exc (A (insert c s)) (cut A B (insert c s) (insert c t)) = exc (A (insert c s)) (cut A B (insert c s) t) - exc (A s) (cut A B s t) + defect A B s t c := by
  have l : A s ≤ A (insert c s) ⊔ cut A B (insert c s) t := (a _ _ (subset_insert c s)).trans (sup_le_sup_left le_sup_left _)
  rw [defect, excess_inf_eq_sub₃ (cut_mono a b (subset_insert ..)),
    show cut A B (insert c s) (insert c t) = cut A B (insert c s) t ⊔ A s by simp only [cut, sup_insert, erase_insert n]; ac_rfl]
  simp only [exc, ← sup_assoc, sup_eq_left.2 l, sup_comm (A s)]; ring

theorem Regular.extend {A A' B : Finset I → Ω.Sub Unit} (h : Regular A' B ε) (k : Regular A (A' ⊔ B) ε) (l : A' ≤ A) (a : Monotone A) (a' : Monotone A')
    (b : Monotone B) (e : 0 ≤ ε) : Regular A B (2 * (Fintype.card I + 1) * ε) := by
  let gap (s t : Finset I) : ℝ := exc (A' s) (cut A' B s t) + exc (A s) (cut A (A' ⊔ B) s t) - exc (A s) (cut A B s t)
  have pos (s t) : 0 ≤ gap s t := by
    have := excess_mono₃ (le_refl (A' s)) (show cut A' B s t ≤ cut A B s t from sup_le_sup_left (sup_mono_fun fun i _ => l (s.erase i)) (B s))
    simp only [gap, show cut A (A' ⊔ B) s t = A' s ⊔ cut A B s t by simp only [cut, Pi.sup_apply, sup_assoc]]
    simp only [exc, ← sup_assoc, sup_eq_left.2 (l s)] at this ⊢; linarith
  have step {s t c} (l : t ⊆ s) (n : c ∉ s) : gap (insert c s) (insert c t) + defect A B s t c ≤ gap (insert c s) t + 2 * ε := by
    have eq {A B : Finset I → Ω.Sub Unit} (a : Monotone A) (b : Monotone B) := excess_cut_insert (t := t) (fun _ _ l => le_sup_of_le_left (a l)) b n
    linarith [eq a b, eq a' b, eq a (a'.sup b), pos s t, show defect .. ≤ _ from h s t c l n, show defect .. ≤ _ from k s t c l n]
  have le (t s) (l : t ⊆ s) : gap s t ≤ 2 * #t * ε := by
    induction t using Finset.induction with
    | empty => simp [gap, cut, exc, ← sup_assoc, sup_eq_left.2 (‹A' ≤ A› s)]
    | insert c t n ih =>
      rw [insert_subset_iff] at l
      have := step (subset_erase.2 ⟨l.2, n⟩) (notMem_erase c s)
      rw [insert_erase l.1] at this; rw [card_insert_of_notMem n]; push_cast
      linarith [ih l.2, show 0 ≤ defect A B (s.erase c) t c from exc_nonneg ..]
  intro s t c l n
  change defect .. ≤ _
  nlinarith [step l n, pos (insert c s) (insert c t), le t _ (l.trans (subset_insert c s)), Nat.cast_le (α := ℝ) |>.2 t.card_le_univ]

namespace Leaves

open Classical in
variable (L) in
def places (s : Finset I) : Finset (I × κ) := {c | c.1 ∈ s ∧ c.2 ∈ L.marks c.1}

@[simp] theorem mem_places {c} : c ∈ L.places s ↔ c.1 ∈ s ∧ c.2 ∈ L.marks c.1 := by simp [places]
theorem inf_places : ((L.places s).inf fun c => (L.frame c.1 c.2).space) = s.inf L.space := by ext; simp [space]; tauto

theorem sup_places (α : I → κ → Cell G) : ((L.places s).sup fun c => (T (mark c.2)).D (L.frame c.1 c.2) (α c.1 c.2)) = s.sup (L.thinLeafRelation (T ∘ mark) α) :=
  eq_of_forall_ge_iff fun _ => by simp [thinLeafRelation]; tauto

theorem prod_places (α : I → κ → Cell G) : ∏ c ∈ L.places s, (L.frame c.1 c.2).unit * (α c.1 c.2).area = ∏ i ∈ s, L.jets α i :=
  prod_finset_product _ _ _ fun _ => mem_places

theorem defect_le {p : Pick Ω G I κ} (v : p.Valid L F.const U) (o : L.Off F U) {X} {K B : Finset I → Ω.Sub Unit} (x : On U X)
    (on : ∀ s, ∀ i ∉ s, On ((v.flags o).sites i)ᶜ (K s) ∧ On ((v.flags o).sites i)ᶜ (B s)) (l : t ⊆ s) (n : c ∉ s) {e : J ↪ I} (eq : univ.map e = insert c t)
    (h : Cube.coh (fun r => X ⊓ (s \ t).inf L.space ⊓ (univ.inf fun j => L.space (e j)) ⊓ rᶜ.inf (p.one ∘ e) ⊓ K (s \ t ∪ r.map e)) (fun r => B (s \ t ∪ r.map e))
      (Fintype.card J - 1) ≤ ε * ((∏ j, L.jets p.cell (e j)) * ∏ i ∈ s \ t, L.jets p.cell i)) :
    defect (fun s => X ⊓ L.corner p.one s ⊓ K s) B s t c ≤ ε * L.weight p.cell := by
  let Φ := v.flags o
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (eq.ge (mem_insert_self c t))
  have all : s \ t ∪ univ.map e = insert (e j) s := by rw [eq, union_insert, sdiff_union_of_subset l]
  have dis : Disjoint (s \ t) (univ.map e) := by simp [eq, n, sdiff_disjoint]
  have face : (univ.erase j).map e = t := by rw [map_erase, eq, erase_insert (mt (l ·) n)]
  have sub (r : Finset J) : s \ t ∪ r.map e ⊆ insert (e j) s := all ▸ union_subset_union_right (by simp)
  set A := fun s => X ⊓ L.corner p.one s ⊓ K s
  set A' := fun r : Finset J => X ⊓ (s \ t).inf L.space ⊓ (univ.inf fun j => L.space (e j)) ⊓ rᶜ.inf (p.one ∘ e) ⊓ K (s \ t ∪ r.map e)
  set B' := fun r : Finset J => B (s \ t ∪ r.map e)
  set u := (insert (e j) s)ᶜ
  have far {i Y} (m : i ∈ s \ t ∪ univ.map e) := Φ.on_far (X := Y) (notMem_compl.2 (all.le m))
  have out (r) (i) (m : i ∈ u) := on _ i (mt (sub r ·) (mem_compl.1 m))
  have a (r) : On (Φ.away u) (A' r) := Class.inf _ (Class.inf _ (Class.inf _ (Class.inf _ (Φ.on_away fun i _ => v.off_of o x i)
    (Class.finsetInf _ fun i m => far (mem_union_left _ m) (Φ.on_space i))) (Class.finsetInf _ fun i _ => far (by simp) (Φ.on_space (e i))))
      (Class.finsetInf _ fun i _ => far (by simp) (Φ.on_one (e i)))) (Φ.on_away (out r · · |>.1))
  have b (r) : On (Φ.away u) (B' r) := Φ.on_away (out r · · |>.2)
  have top (r) : A (s \ t ∪ r.map e) = A' r ⊓ u.inf p.one := by
    have k : u.inf p.one ≤ u.inf L.space := inf_mono_fun fun i _ => (Φ.one_le i).trans (Φ.two_le i)
    have c : (s \ t ∪ r.map e)ᶜ = rᶜ.map e ∪ u := by
      have := map_subset_map (f := e) |>.2 (subset_univ r)
      simp only [u, ← all, compl_eq_univ_sdiff r, Finset.map_sdiff]; clear * - dis this; rw [Finset.disjoint_left] at dis; ext i; specialize @this i; specialize @dis i
      simp only [mem_compl, mem_union, Finset.mem_sdiff] at *; tauto
    simp only [A, A', v.corner o]
    erw [Φ.corner_eq (Φ.one_le.trans Φ.two_le), c, ← union_compl (insert (e j) s), inf_union, inf_union, inf_inf_inf_comm, inf_eq_right.2 k, ← all, inf_union,
      inf_map, inf_map]
    simp only [inf_assoc, inf_comm (K _)]; rfl
  have cuts (r) : cut A B (s \ t ∪ r.map e) t = cut (A' · ⊓ u.inf p.one) (B' · ⊔ ⊥) r (univ.erase j) := by
    rw [cut, cut, sup_bot_eq, ← congrArg (Finset.sup · _) face, sup_map]
    simp only [Function.comp_def, ← top, map_erase, erase_union_distrib, fun i => erase_eq_of_notMem (disjoint_right.1 dis (mem_map_of_mem e (mem_univ i))), B']
  have hi := cuts univ; have lo := cuts (univ.erase j); have mid := top (univ.erase j)
  rw [all] at hi; rw [face, sdiff_union_of_subset l] at lo mid
  rw [defect, hi, lo, mid, weight, ← prod_mul_prod_compl (insert (e j) s), ← mul_assoc]
  have key {r} := inf_cut (s := r) (t := univ.erase j) a b (Φ.on_inf Φ.on_one) (Class.bot _)
  have last := mul_le_mul_of_nonneg_right ((defect_le_coh A' B' j).trans h) (rk_nonneg (u.inf Φ.one))
  rw [← excess_inf_eq_mul_rank (Class.inf _ (a _) (class_cut _ a b)) (class_cut _ a b) (Φ.on_inf Φ.on_one), Φ.rk_inf_one, mul_comm (∏ _, _), ← Finset.prod_map _ e, ← prod_union dis, all] at last
  refine le_trans ?_ last
  exact excess_le_of_inf (fun y h => ⟨⟨h.1.1, (sup_bot_eq (cut A' ..)).le (key.le ⟨h.1.2, h.2⟩).2⟩, h.1.2⟩) fun y h => (key.ge ⟨h.1.1.2, inl h.2⟩).2

theorem exists_width_le (T : V → Frame Ω G P) : ∃ t : Width, t.Pos ∧ ∀ v, (T v).width ≤ t :=
  have ⟨t, h⟩ := Finite.exists_le (T · |>.width); ⟨t ⊔ 1, Width.pos_one.mono le_sup_right, fun v => le_sup_of_le_left (h v)⟩

theorem eventually_pos (e : J ↪ I) (u : Finset (I × κ)) :
    ∀ᶠ α in thins G I κ, 0 < (∏ j, L.jets α (e j)) * ∏ c ∈ u, (L.frame c.1 c.2).unit * (α c.1 c.2).area :=
  (eventually_all.2 fun i => eventually_all.2 fun c => (tendsto_thins i c).eventually Cell.thin_ne_zero).mono fun _ n =>
    have p (i c) := mul_pos (L.frame i c).unit_pos (Cell.area_pos.2 (n i c)); mul_pos (prod_pos fun _ _ => prod_pos fun _ _ => p ..) (prod_pos fun _ _ => p ..)

theorem Hang.on (h : Hang F U L W T mark) : On U (joint T) ∧ ∀ u v ψ, On U ((T u).D (T v) ψ) :=
  ⟨Class.finsetInf _ fun v _ => On.mono (Frame.on_space _) (h.frame v).2, fun u v _ => On.mono (on_D ..) (Set.union_subset (h.frame u).2 (h.frame v).2)⟩

theorem Hang.off_rel (h : Hang F U L W T mark) {p : Pick Ω G I κ} (v : p.Valid L F.const U) {i} (n : i ∉ s) :
    On ((v.flags h.toOff).sites i)ᶜ ((univ.sup fun c => W.diag T c (W.cell c)) ⊔ s.sup (L.thinLeafRelation (T ∘ mark) p.cell)) :=
  Class.sup _ (Class.finsetSup _ fun _ _ => v.off_of _ (h.on.2 ..) i) (Class.finsetSup _ fun _ m => v.on_compl_flag_sites_relation_of_ne _ (fun _ => (h.frame _).2) (ne_of_mem_of_not_mem m n))

variable [S.Smooth]

theorem Hang.regular (h : Hang F U L W T mark) (range : L.range = L.space) (pos : 0 < ε) : ∀ᶠ p in L.picks F.const,
    Regular (joint T ⊓ L.corner p.one ·) ((univ.sup fun c => W.diag T c (W.cell c)) ⊔ ·.sup (L.thinLeafRelation (T ∘ mark) p.cell)) (ε * L.weight p.cell) := by
  simp only [Regular, eventually_all]
  intro s t c l n
  have : LinearOrder ↥(insert c t) := IsWellOrder.linearOrder WellOrderingRel
  have : Nonempty ↥(insert c t) := ⟨c, mem_insert_self ..⟩
  let e := Function.Embedding.subtype (· ∈ insert c t)
  obtain ⟨w, pw, le⟩ := exists_width_le (L.frames T e (L.places (s \ t)))
  obtain ⟨δ, pd, small⟩ := exists_pos_mul_lt pos (∏ v, (T v).unit * G.vol w)
  obtain ⟨η, k, pη⟩ := ((S.scalars.regular (Fintype.card (V ⊕ L.Leaf e (L.places (s \ t))) + Fintype.card ↥(insert c t)) δ pd).and self_mem_nhdsWithin).exists
  have key := eventually_one (L := L) (q := fun α x => ∀ n ∈ Finset.range _, (L.twigs W mark e (L.places (s \ t)) α).coh (L.frames T e _) (x ∘ e) n ≤ ε * _) <|
    ((h.fits e (fun a m j => by have := j.2; simp [e] at m ⊢; clear * - m n this; grind) pη le).and (L.eventually_pos e (L.places (s \ t)))).mono fun α f =>
      h.general e (ρ := 1) f.1 (k _ _ _ _ _ _ le_self_add le_add_self f.1)
        ((congrArg _ (twigs_unit (p := pw) ..)).trans_lt ((mul_assoc ..).symm.trans_lt (mul_lt_mul_of_pos_right ((mul_comm ..).trans_lt small) f.2)))
        (fun _ => by rw [range]) (by simp)
  filter_upwards [eventually_valid h.countable, key] with p v coh
  have := defect_le (K := fun _ => ⊤) (ε := ε) (e := e) v h.toOff h.on.1 (fun _ _ n => ⟨Class.top _, h.off_rel v n⟩) l n (attach_map_val ..) <| by
    simpa only [Twigs.coh, colouredForest_joint, funext (colouredForest_rel L W T mark e _ _), inf_places, sup_places, prod_places, inf_top_eq, sup_union, sup_map, sup_assoc,
      Function.comp_def] using coh _ (mem_range.2 (Nat.sub_one_lt Fintype.card_ne_zero))
  simpa only [inf_top_eq, defect] using this

theorem negative (F : S.Ground) {n : ℕ} {c w : ℝ} (far : G.far S.bound n ≤ c) (pw : 0 < w) (T : V → Frame Ω G P) : ∃ C, ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
    ∀ {I κ : Type} [Fintype I] [Fintype κ] {L : Leaves Ω G P I κ} {U o} (e : Fin m ↪ I) (u : Finset (I × κ)), Hang F U L W T (fun _ => o) → (∀ c, W.tip c ≠ o) →
      (∀ c ∈ u, ∀ j, e j ≠ c.1) → Fintype.card V + #u ≤ n → (∀ v a, (T v).width a ≤ w) → (∀ c ∈ u, ∀ a, (L.frame c.1 c.2).width a ≤ w) →
      (∀ j, L.range (e j) = L.space (e j) ∧ ∃ k, L.marks (e j) = {k} ∧ ∀ a, (L.frame (e j) k).width a = c / m * w) → ∀ k, ∀ᶠ p in L.picks F.const,
        (L.twigs W (fun _ => o) e u p.cell).coh (L.frames T e u) (p.two ∘ e) k ≤
          (if k < 2 * G.m then ε else C) * ((∏ j, L.jets p.cell (e j)) * ∏ c ∈ u, (L.frame c.1 c.2).unit * (p.cell c.1 c.2).area) := by
  obtain ⟨C, neg⟩ := S.scalars.negative n c far
  refine ⟨C * (∏ v, (T v).unit * G.vol fun _ => w) + 1, fun ε pos => ?_⟩
  obtain ⟨δ, pd, small⟩ := exists_pos_mul_lt pos (∏ v, (T v).unit * G.vol fun _ => w)
  filter_upwards [neg δ pd, (tendsto_const_div_atTop_nhds_zero_nat c).eventually_le_const one_pos] with m neg one I κ _ _ L U o e u h root d card wt wu fan k
  obtain ⟨η, neg, pη⟩ := (neg.and self_mem_nhdsWithin).exists
  choose range x marks width using fan
  classical
  refine eventually_two (q := fun α x => (L.twigs W (fun _ => o) e u α).coh _ (x ∘ e) k ≤ _ * ((∏ j, L.jets α (e j)) * ∏ c ∈ u, (L.frame c.1 c.2).unit * (α c.1 c.2).area)) <|
    ((h.fits e d (t := fun _ => w) pη ?_).and (L.eventually_pos e u)).mono fun α f => (h.general e (ρ := 2) f.1 (neg _ _ _ _ _ (.inl o) (by simp [marks]; omega) f.1
      (Sum.forall.2 (by simpa using root)) (forall_mem_map.2 fun _ _ => rfl) (fun j => ?_) k) ?_ range (by simp)).mono fun _ h => h k (mem_singleton_self k)
  · rintro (v | ⟨j, y, l⟩ | c) a
    exacts [wt v a, by obtain rfl := mem_singleton.1 (marks j ▸ l); exact (width j a).trans_le (mul_le_of_le_one_left pw.le one), wu c c.2 a]
  · refine ⟨.inr (.inl ⟨j, x j, by simp [marks]⟩), eq_singleton_iff_unique_mem.2 ⟨mem_map_of_mem _ (mem_univ _), forall_mem_map.2 fun y _ => ?_⟩, rfl, funext (width j)⟩
    simpa [Subtype.ext_iff] using (marks j).le y.2
  rw [twigs_unit (p := Width.pos_const.2 pw), ← mul_assoc]
  exact mul_lt_mul_of_pos_right (by split_ifs <;> linarith) f.2

end Leaves

open Leaves
variable [S.Smooth]

theorem IsForest.regular {M : κ → Frame Ω G P} {A B n t} (f : IsForest S F M A B U n t) {L : Leaves Ω G P I κ} (o : L.Off F U) (r : L.range = L.space) (e : 0 < ε) :
    ∀ᶠ p in L.picks F.const, Regular (A ⊓ L.corner p.one ·) (B ⊔ ·.sup (L.thinLeafRelation M p.cell)) (ε * L.weight p.cell) := by
  obtain ⟨V, E, _, _, W, T, w, -, h, m, rfl, rfl⟩ := f
  choose mark eq spare using m
  exact funext eq ▸ Hang.regular (U := ⋃ v, (T v).sites) ⟨{ o with off i k := (o.off i k).mono_left (Set.iUnion_subset (h · |>.2.1)) },
    Set.countable_iUnion (T · |>.countable), w, fun v => ⟨(h v).1, Set.subset_iUnion (T · |>.sites) v⟩, spare⟩ r e

@[simps] def edge (β : Cell G) : Forest G (Fin 2) Unit := ⟨0, 1, fun _ => β, fun _ _ _ => rfl, Fin.val, by simp⟩

@[simp] theorem edge_load (β : Cell G) (v) : (edge β).load v = β.peak := by fin_cases v <;> simp [load_eq]

theorem small_of {β : Cell G} (s : β.supp ⊆ S.nhd) : S.Small β := ⟨1, 1, .inl fun _ m => by simpa using s m⟩

variable (F) in
theorem exists_positive (v : ℕ) (pv : 0 < v) (pos : 0 < ε) : ∃ δ > 0, ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder J] {L : Leaves Ω G P I (Fin 2)} {U β M} (e : J ↪ I),
    Hang F U L (edge β) M id → β.supp ⊆ S.nhd → β ≠ 0 → (∀ a, S.bound * β.peak a ≤ δ) →
      (∀ j, L.range (e j) = L.space (e j) ∧ L.marks (e j) = {0} ∧ ∀ a, (L.frame (e j) 0).width a ≤ δ) →
      (∀ a, 1 + ∑ j, (L.frame (e j) 0).width a ≤ (M 0).width a + (M 1).width a ∧ (M 0).width a + (M 1).width a + ∑ j, (L.frame (e j) 0).width a ≤ v) →
        ∀ᶠ p in L.picks F.const, ∀ k ∈ Icc 1 (Fintype.card J), (L.twigs (edge β) (fun _ => 0) e ∅ p.cell).coh (L.frames M e ∅) (p.two ∘ e) k ≤
          ε * ((M 0).unit * (M 1).unit * β.area) * ∏ j, L.jets p.cell (e j) := by
  have pt : Width.Pos fun _ => (v : ℝ) := by simpa
  have vol := G.vol_pos pt
  obtain ⟨δ, pd, le, small⟩ : ∃ δ > 0, δ ≤ (8 * v : ℝ)⁻¹ ∧ G.loss v * δ * G.vol (fun _ => v) < ε / 2 := Eventually.exists_gt <|
    (eventually_le_nhds (by positivity)).and ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (half_pos pos))
  refine ⟨δ * v, by positivity, fun {I J _ _ _ L U β M} e h supp ne peak fan sum => ?_⟩
  replace h : Hang F U L (edge β) M fun _ => 0 := { h with spare := fun _ => h.spare 0 }
  have area := Cell.area_pos.2 ne
  choose range marks width using fan
  obtain ⟨η, rule, pη⟩ := ((S.scalars.positive (Fintype.card (Fin 2 ⊕ L.Leaf e ∅)) v pv (ε / 2 * β.area / G.vol (fun _ => v) ^ 2) (by positivity)).and self_mem_nhdsWithin).exists
  have total : ∑ u, (L.frames M e ∅ u).width = (M 0).width + (M 1).width + ∑ j, (L.frame (e j) 0).width := by
    simp [frames, Fintype.sum_sigma, fun j => sum_attach (L.marks (e j)) (L.frame (e j) · |>.width), marks]
  have hi : ∑ u, (L.frames M e ∅ u).width ≤ fun _ => (v : ℝ) := total.trans_le fun a => by simpa using (sum a).2
  classical
  refine eventually_two (q := fun α x => ∀ k ∈ _, (L.twigs (edge β) (fun _ => 0) e ∅ α).coh _ (x ∘ e) k ≤ _ * ∏ j, L.jets α (e j)) <|
    ((h.fits e (t := fun _ => v) (by simp) pη fun u => (single_le_sum (fun u _ => (width_pos _).le) (mem_univ u)).trans hi).and (L.eventually_pos e ∅)).mono fun α f =>
      h.general e (ρ := 2) f.1 (rule _ _ _ _ _ _ (.inl 0) ∅ δ le_rfl f.1 (Sum.forall.2 ⟨fun _ => ⟨rfl, supp⟩, fun c => ⟨rfl, f.1.supp (mem_map_of_mem _ (mem_univ c))⟩⟩)
        (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨by simp, fun _ => ⟨.inl (), rfl⟩⟩, fun c _ => ⟨.inr c, rfl⟩⟩) (by simp [marks]) (by simp) ⟨pd.le, le⟩
        (fun j _ a => by simpa [colouredForest_width, marks] using width j a) (fun a => ?_) ⟨le_of_le_of_eq (fun a => ?_) total.symm, hi⟩) ?_ range (by simp)
  · rw [show (L.twigs (edge β) (fun _ => 0) e ∅ α).thinᶜ = {.inl ()} by ext (_ | _) <;> simp [-Sum.exists, -Sum.forall]]; simpa using peak a
  · simpa [colouredForest_width, marks, pv.ne'] using (sum a).1
  have p := f.2
  rw [twigs_unit (p := pt), show (L.twigs (edge β) (fun _ => 0) e ∅ α).thinᶜ = {.inl ()} by ext (_ | _) <;> simp [-Sum.exists, -Sum.forall]]
  have := (M 0).unit_pos; have := (M 1).unit_pos
  simp only [prod_singleton, twigs_cell, Sum.elim_inl, edge_cell, Fin.prod_univ_two, prod_empty, mul_one] at p ⊢
  field_simp; linarith

variable (G) in
theorem exists_onto (t : ℝ) : ∃ ρ : ℝ, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} [S.Smooth]
    (F : S.Ground), ∀ ε > 0, ∀ᶠ α in G.thin, ∀ M ∈ F.frames, ∀ N ∈ F.frames, Disjoint M.sites N.sites →
      (∀ a, M.width a ∈ Set.Icc t⁻¹ t ∧ N.width a ∈ Set.Icc t⁻¹ t) → ∃ X, F.const X ∧ On M.sitesᶜ X ∧ X ≤ N.space ∧
        rk X ≤ ρ * (N.unit * α.area) ∧ exc (M.space ⊓ N.space) (M.D N α ⊔ M.space ⊓ X) ≤ ε * (M.unit * (N.unit * α.area)) := by
  obtain ⟨v, big⟩ := exists_nat_gt (2 * t * t)
  refine ⟨G.gens v, fun {Ω _ _ _ P _ S _} F ε pos => ?_⟩
  obtain pt | pt := le_or_gt t 0; · exact .of_forall fun _ M _ _ _ _ h => by linarith [(h 0).1.2, M.width_pos 0]
  have pv : (0 : ℝ) < v := lt_trans (by positivity) big
  have pb := S.bound_pos
  obtain ⟨η, rule, pη : 0 < η⟩ := ((S.scalars.positive 2 v (mod_cast pv) (ε / 2 / (2 * t) ^ (2 * G.m)) (by positivity)).and self_mem_nhdsWithin).exists
  filter_upwards [Cell.thin_ne_zero, Cell.thin_support S.nhd_mem, Cell.thin_peak_le (w := fun _ => η * t⁻¹) (Width.pos_const.2 (by positivity)),
    Cell.thin_peak_le (w := fun _ => t⁻¹ / S.bound) (Width.pos_const.2 (by positivity))] with α ne supp thin fit M m N n d w
  let X : Twigs G (Fin 2) Unit Unit := ⟨edge α, univ, fun _ => univ, by simp, Subsingleton.pairwise, by simp⟩
  have mem : ∀ k, ![M, N] k ∈ F.frames := Fin.forall_fin_two.2 ⟨m, n⟩
  replace w (k a) : (![M, N] k).width a ∈ Set.Icc t⁻¹ t := by fin_cases k; exacts [(w a).1, (w a).2]
  have f : X.Fits S.toFrames ![M, N] η fun _ => 2 * t := ⟨⟨⟨(F.subset <| mem ·), by simp [Pairwise, Fin.forall_fin_two, d, d.symm]⟩, fun _ => small_of supp,
    fun k a => by simpa [X] using ((le_div_iff₀' pb).1 (fit a)).trans (w k a).1⟩, fun k a => (w k a).2.trans (by linarith), fun _ => supp,
      fun _ => by constructor <;> exact fun a => (thin a).trans (mul_le_mul_of_nonneg_left (w _ a).1 pη.le)⟩
  have coh := rule _ _ _ X _ _ 0 univ 0 le_rfl f (fun _ => ⟨rfl, supp⟩) (by simp [X, Fin.forall_fin_two]) (fun _ => rfl) le_rfl ⟨le_rfl, by positivity⟩ (by simp)
    (by simp [X, -univ_unique]) ⟨fun a => by
      have : (v : ℝ)⁻¹ * (2 * t) ≤ t⁻¹ := by field_simp; linarith
      simpa [X, Twigs.width, -univ_unique] using this.trans (w 0 a).1, fun a => by simpa [two_mul] using add_le_add (w 0 a).2 (w 1 a).2⟩
  have := M.unit_pos; have := N.unit_pos; have := Cell.area_pos.2 ne
  have := Twigs.general_neBot f.sites F.rich (F.const_space <| mem ·) coh.le_rk
  obtain ⟨x, le, const, fresh⟩ := ((coh.eventually (ε := ε / 2 * (M.unit * (N.unit * α.area))) f.sites (F.const_space <| mem ·) (const_diag f.toWide mem)
    (by positivity)).and (Choice.eventually_const.and (Choice.eventually_fresh M.countable))).exists
  have sub : x.sub () ≤ N.space := by simpa [X, Twigs.space] using x.le ()
  refine ⟨x.sub (), const _, On.compl (x.on_sub ()) (.union_right (by simpa [X, Twigs.sites]) (fresh _)), sub, by simp [x.rk_sub, X, Twigs.jets], ?_⟩
  refine le_trans (excess_mono₃ (by simp [-univ_unique]) ?_) ((Cube.coh_top ..).trans (((single_le_sum (fun _ _ => Cube.coh_nonneg ..) (by simp)).trans le).trans_eq ?_))
  · simp [X, Twigs.rel, Forest.diag, compl_singleton, inf_assoc, inf_eq_right.2 sub]
  simp [X, Twigs.unit]; field_simp; ring

end SteinbergForms.Cycle.Split
