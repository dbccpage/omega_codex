import Gln.GaussianModel.AllRanks.Code.Main

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent Maass RamanujanBound Lin.Sub Finset Function Grand Grand.Code
open scoped Pointwise

section
variable {L : Lin} [Tensor L] [Complete L] [Products L] {c J κ : Type} [Fintype c] [Fintype J] [Fintype κ] [Nonempty κ]

theorem matches_of_rate {I K : Type} [Nonempty c] [Fintype I] [Nonempty I] [Fintype K] [DecidableEq K] {level : K → ℕ} {W : Finset K → Finset (c → Op L)}
    {X : I → L.Sub c} {k η : ℝ} {e m b : ℕ} (hard : HardWith L k) (two : ∀ x : L.M, x + x = 0 → x = 0) (h : RayValues e level W X)
    (few : Fintype.card I + Fintype.card J ≤ m) (b0 : 0 < b) (small : 16800000 * ((e + 1) * (8 * m + 8) : ℕ) ^ 3 * k ^ 3 / √b ≤ η) :
    Matches (W univ) J (2 * 2 ^ b) η := by
  intro S₀ c0 P ind
  have E1 : m ≤ (e + 1) * (8 * m + 8) := by nlinarith
  obtain ⟨l₁, big, l3, E2⟩ : ∃ l, 8 * m + 2 ≤ 2 ^ l ∧ 3 ≤ l ∧ (e + 1) * (l + 5) ≤ (e + 1) * (8 * m + 8) :=
    ⟨8 * m + 3, le_trans (by simp) Nat.lt_two_pow_self.le, by simp, le_rfl⟩
  generalize (e + 1) * (8 * m + 8) = E at small E1 E2
  classical
  have m0 : 0 < m := Fintype.card_pos.trans_le (le_of_add_le_left few)
  have up : Monotone W := fun s t l a m => by simpa [union_eq_right.2 l] using (h.mul (disjoint_sdiff (t := t)) a m 1 (h.one_mem _)).2
  have levels (l : ℕ) : (e + 1) * (4 * l + l₁ + 1) ≤ E * 2 ^ l := by grw [← E2, mul_assoc]; gcongr; nlinarith [l.lt_two_pow_self]
  obtain ⟨n, last, early⟩ := Nat.findX (p := fun l => Fintype.card c ≤ 2 ^ (E * 2 ^ l))
    ⟨Fintype.card c, Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (le_trans (by nlinarith) (levels _)))⟩
  let P' (s : Finset K) (a) (j : I ⊕ J) := mulBy (W (s ∪ ({k | level k = 2} : Finset K))) (j.elim X (P a))
  have mono (a j) : Monotone (P' · a j) := fun _ _ l => sup_mono (up (union_subset_union_left l))
  obtain ⟨s, q, G, half, H⟩ := exists_smoothing level (f := fun a s => ∑ j, rk (P' s a j)) (M := m * Fintype.card c) (by positivity)
    (fun a _ _ l => sum_le_sum fun j _ => rk_mono (mono a j l)) (fun a s => le_add_of_nonneg_of_le (sum_nonneg (by simp)) (by grw [rk_le_card, ← few]; simp))
    l₁ n fun l lt => h.many _ ((Nat.pow_le_pow_right two_pos (le_trans (by nlinarith) (levels l))).trans (le_of_not_ge (early l lt)))
  have new (l) : Disjoint {q l} (s ∪ ({k | level k = 2} : Finset K)) := by simp [(H l).1, (H l).2.1]; omega
  obtain ⟨S, cS, oP, oP', oW⟩ : ∃ S : Set Site, S.Countable ∧ (∀ a j, On S (P a j)) ∧ (∀ a j, On S (P' s a j)) ∧ ∀ l, ∀ u ∈ W {q l}, ∀ v, On Sᶜ (u v).graph := by
    obtain ⟨T, x, y⟩ := Indep.exists_common (X := Sum.elim (fun p : _ × J => P p.1 p.2) fun p : _ × _ => P' s p.1 p.2)
      (Y := fun p : (Σ l, W {q l}) × c => (p.1.2.1 p.2).graph) (by
        rintro (p | ⟨a, j⟩) ⟨⟨l, u⟩, v⟩; exact ind _ _ _ (up (subset_univ _) u.2) v
        refine mulBy_mem (P := GaussianFoundations.Apart _) (fun b m w => Op.apart_iff.1 ((h.mul (new l) _ u.2 b m).1 v w).symm) ?_
        cases j; exacts [h.plain .., ind _ _ _ (up (subset_univ _) u.2) v])
    obtain ⟨S, l, cS, x⟩ := On.exists_countable_family x
    exact ⟨S, cS, fun a j => x (.inl (a, j)), fun a j => x (.inr (a, j)), fun k u m v => On.mono (y (⟨k, u, m⟩, v)) (by simpa)⟩
  have ex (l : ℕ) : ∃ t : Scale L Sᶜ c, l < n → (∀ v, t.cluster v < 2 ^ (E * 2 ^ l)) ∧ ∀ a ∈ G, ∀ j, exc (spread t.u (P' s a j)) (P' s a j) ≤ Fintype.card c / 8 ^ l := by
    by_cases lt : l < n; swap
    · exact ⟨⟨fun v => Fintype.equivFin c v, 1, fun _ _ => (lying _ _).one_mem, fun _ => rfl, by simp +contextual [Fin.val_inj]⟩, (absurd · lt)⟩
    obtain ⟨-, lev, inc⟩ := H ⟨l, lt⟩
    obtain ⟨f, bound, rich⟩ := h.rich (q ⟨l, lt⟩)
    obtain ⟨t, rfl, loss⟩ := exists_scale f rich cS (oW _)
    refine ⟨t, fun _ => ⟨fun v => (bound v).trans_le (Nat.pow_le_pow_right two_pos (le_trans (by rw [lev]; exact Nat.mul_le_mul_right _ e.le_succ) (levels l))), fun a g j => ?_⟩⟩
    have sub : mulBy (W {q ⟨l, lt⟩}) (P' s a j) ≤ P' (insert (q ⟨l, lt⟩) s) a j := Finset.sup_le fun u m => Lin.Map.image_le_iff.2 (mulBy_le.2 fun b k x x' =>
      Lin.Map.mem_preimage.2 (mem_mulBy (u := u * b) (by simpa using (h.mul (new _) u m b k).2) x'))
    have one := (single_le_sum (fun j _ => sub_nonneg.2 (rk_mono (mono a j (subset_insert _ s)))) (mem_univ j)).trans ((sum_sub_distrib ..).trans_le (inc a g))
    grw [excess_triangle₄, loss _ (oP' a j) fun x => mem_mulBy (h.one_mem _), sub, excess_of_ge₂ (mono a j (subset_insert ..)), one, lev, pow_add _ (4 * _), pow_mul,
      ← show (8 : ℝ) ≤ 2 ^ 4 by norm_num]
    rify at big; field_simp; linarith
  choose t good using ex
  obtain ⟨U, lU, cU, oU⟩ := (lies_pi.2 fun p : ℕ × c × c => (t p.1).lies p.2.1 p.2.2).exists_countable
  obtain ⟨Q, φ, o, apart, unit, close⟩ := (matched_of_smooth (P := fun a : G => P' s a) (l₁ := .inl) hard two cU
    ⟨n, fun l => { t l with lies v w := oU.apply (l, v, w) }, last, fun l lt => (good l lt).1⟩ b0 (by simpa using half)
    (fun _ _ => On.mono (oP' ..) (Set.subset_compl_comm.1 lU)) (by simp; omega) (fun a j l lt => (good l lt).2 a a.2 j)
    (fun _ => (h.gaps (by simp +contextual)).mono (by positivity) (by norm_cast; nlinarith)) (cS.union c0)).mono small
  have off (s) {X : L.Sub c} (x : On S X) := (o s).off_compl (On.inl x)
  refine ⟨fun s => (Q s).map Subtype.val, φ, fun s => ((o s).subset (by simp)).map _, fun a => ?_, unit, fun j δ near => ?_⟩
  · simp only [Partition.map_apply, Finset.sup_eq_bot_iff]; clear * - apart; grind
  have k (b) := (Q b).dist_mix_le (c := δ) (fun a => off b (oP a j)) (fun a => off b (oP' a (.inr j))) fun a => by
    have l : P a j ≤ P' s a (.inr j) := fun x => mem_mulBy (h.one_mem _)
    rw [dist_of_le l, ← excess_of_ge₂ l]; exact (excess_mono₃ (sup_mono (up (subset_univ _))) le_rfl).trans (near a)
  rw [← Partition.mix_comp _ _ fun _ => off _ (oP ..), ← Partition.mix_comp _ _ fun _ => off _ (oP ..)]
  grw [dist_triangle4 _ ((act φ).image ((Q true).mix (P' s · (.inr j)))) ((Q false).mix (P' s · (.inr j))), close, Lin.Map.dist_image_le, k, dist_comm, k]; linarith

def Pigeon {Φ : Type*} (p : Φ → c → Op L) (V : Set Φ) (ι : J → Type) [∀ j, Finite (ι j)] (R : ℕ) (η : ℝ) : Prop :=
  ∀ (G : L.Sub Unit) (P : Fin R → ∀ j, L.Sub (ι j × c)) (S T : Set Site), S.Countable → T.Countable → (∀ f ∈ V, ∀ v, Lies T (p f v)) →
    On Tᶜ G → (∀ a j, On Tᶜ (P a j)) → (∀ a j, P a j ≤ G.pow _) →
    ∃ (Q : Bool → Partition L (Fin R)) (φ : c → Op L), (∀ a, Q true a = ⊥ ∨ Q false a = ⊥) ∧ (∀ b, (Q b).In (On (S ∪ T)ᶜ)) ∧
      (∀ v, IsUnit (φ v) ∧ Lies Tᶜ (φ v)) ∧ ∀ j δ, (∀ a, exc (Transport.spread (fun f v => p f v.2) V (P a j)) (P a j) ≤ δ) →
        dist ((Transport.diag fun v : ι j × c => φ v.2).image ((Q true).mix (P · j))) ((Q false).mix (P · j)) ≤ 4 * δ + η * (Fintype.card c * rk G)

theorem pigeon_of_matches {ι : J → Type} [∀ j, Finite (ι j)] (e : ∀ j, ι j ↪ κ) {W R η} (h : Matches W (J ⊕ Option κ) R η) {Φ : Type*} {p : Φ → c → Op L}
    {V : Set Φ} (sub : ∀ u ∈ W, ∃ f ∈ V, p f = u) : Pigeon p V ι R (η * (Fintype.card κ * (1 + 2 * Fintype.card κ * (Fintype.card κ + 1)))) := by
  intro G P S T cS cT oV oG oP le
  have oW : ∀ u ∈ W, ∀ v, Lies T (u v) := fun u m => let ⟨f, m, e⟩ := sub u m; e ▸ oV f m
  have keep {Y : L.Sub κ} (o : On Tᶜ Y) {X} (l : X ≤ Y.left c) : (W.sup fun u => (act fun p : κ × c => u p.2).image X) ≤ Y.left c :=
    Finset.sup_le fun u m => Lin.Map.image_le_iff.2 fun x k => Lin.Map.mem_preimage.2 (mem_left.2 fun v =>
      Op.apply_mem (On.indep_compl (Op.lies_iff.1 (oW u m v)) o).symm (mem_left.1 (l k) v))
  let f (j) : Mat (κ × c) (ι j × c) := .pull (Prod.map (e j) id)
  let P' (a) := Sum.elim (fun j => (P a j).comap (f j) ⊓ (G.pow κ).left c) fun o : Option κ => (G.map (lineAt o)).left c
  have oP' (a) : ∀ j, On Tᶜ (P' a j) := Sum.rec (fun j => (On _).inf ((On _).comap (oP a j)) ((On _).left ((On _).pow oG))) fun _ => (On _).left ((On _).map oG)
  obtain ⟨V, cV, vG, vP⟩ := Site.exists_large ((eventually_on G).and (Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun j => eventually_on (P' a j)))
  obtain ⟨Q, Φ, o, d, inj, near⟩ := Matches.cells h ((cS.union cT).union cV) cT oW ((On _).pow oG) P' oP' fun a => Sum.rec (fun _ => inf_le_right)
    fun o x m => mem_left.2 fun v => by
      obtain ⟨y, k, e⟩ := mem_left.1 m v
      rw [← e, Lin.Sub.mem_pow, lineAt, Mat.of_app]; intro i; split_ifs; exacts [k, zero_mem _]
  obtain ⟨φ, unit, close⟩ := exists_scalars G Φ inj fun k => by
    simpa only [P', Sum.elim_inr, fun s => (Q s).mix_const ((o s).off_compl (On.inr ((On V).left (κ := c) ((On V).map (f := lineAt k) vG))))] using
      near (.inr k) 0 fun _ => (excess_eq_zero₂.2 (keep ((On _).map oG) le_rfl)).le
  obtain ⟨⟨A, lA, cA, oA⟩, B, lB, cB, oB⟩ := And.intro (On.exists_countable_family fun p : _ × _ => oP p.1 p.2)
    (On.exists_countable_family fun p : _ × _ => o p.1 p.2)
  obtain ⟨Y, cY, oY⟩ := exists_lies φ
  obtain ⟨g, fix, new⟩ := exists_perm_disjoint (cA.union cB) cY cT (Set.subset_compl_iff_disjoint_left.1 (Set.union_subset lA fun _ m n => lB m (.inl (.inr n))))
  refine ⟨Q, fun v => g • φ v, d, fun s => (o s).subset fun _ m n => m (.inl n), fun v =>
    ⟨(unit v).map (MulSemiringAction.toRingHom _ _ g), ((oY.apply v).image g).mono new.subset_compl_left⟩, fun j δ small => ?_⟩
  have fixed (s) : perm g ((Q s).mix (P · j)) = (Q s).mix (P · j) := On.fixed (Partition.In.mix (fun a => On.inr (oB (s, a))) fun a => On.inl (oA (a, j))) fix
  have back (s) : (Q s).mix (P · j) = ((Q s).mix (P' · (.inl j))).map (f j) := by
    rw [← Partition.mix_map _ _ fun a => (o s).off_compl (On.inr (vP a _))]; congr! with a
    refine le_antisymm (fun x m => ?_) (Lin.Sub.map_le_iff.2 inf_le_left)
    have k : (f j).app (fun p => Function.extend (e j) (fun i => x (i, p.2)) 0 p.1) = x := by simp [f, (e j).injective.extend_apply]
    refine ⟨_, ⟨mem_comap.2 (k.symm ▸ m), mem_left.2 fun v => Lin.Sub.mem_pow.2 fun i => ?_⟩, k⟩
    classical dsimp only; rw [extend_def]; split; exacts [Lin.Sub.mem_pow.1 (le a j m) _, zero_mem _]
  have := Fintype.ofFinite (ι j)
  have comm (X : L.Sub _) : (act fun v : ι j × c => φ v.2).image (X.map (f j)) = ((act fun v : κ × c => φ v.2).image X).map (f j) := by ext; simp [f]
  change dist ((act _).image _) _ ≤ _
  rw [← fixed, ← fixed false, ← perm_act, Emb.dist_eq, back, back, comm]
  grw [dist_map_le, dist_triangle, close ((Q true).mix (P' · (.inl j))) ((Q _).mix_le_iff'.2 fun _ => inf_le_of_left_le inf_le_right), near _ δ fun a => ?_]
  · simp only [rk_pow, Nat.card_eq_fintype_card]; linarith [(exc_nonneg ..).trans (small (Q true).exists_ne_bot.choose)]
  refine (excess_mono₃ (_root_.le_inf (Finset.sup_le fun u m => Lin.Map.image_le_iff.2 fun x k => ?_) (keep ((On _).pow oG) inf_le_right)) le_rfl).trans
    ((excess_inf_right_le ..).trans ((excess_comap_le₄ ..).trans (small a)))
  obtain ⟨u, n, rfl⟩ := sub u m
  simpa [f] using Transport.mem_spread (ρ := fun f (v : ι j × c) => p f v.2) n (mem_comap.1 k.1)

end

@[fun_prop] def Poly (f : ℕ → ℕ) : Prop := ∃ C, ∀ l ≥ 2, f l ≤ l ^ C

namespace Poly
variable {f g : ℕ → ℕ}

@[fun_prop] theorem id : Poly fun l => l := ⟨1, by simp⟩

@[fun_prop] theorem const (a : ℕ) : Poly fun _ => a := ⟨a, fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h _)⟩

@[fun_prop] theorem mul : Poly f → Poly g → Poly fun l => f l * g l
  | ⟨a, p⟩, ⟨b, q⟩ => ⟨a + b, fun l h => pow_add l a b ▸ Nat.mul_le_mul (p l h) (q l h)⟩

@[fun_prop] theorem add : Poly f → Poly g → Poly fun l => f l + g l
  | ⟨a, p⟩, ⟨b, q⟩ => ⟨a + b + 1, fun l h => by
    have x := (p l h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have y := (q l h).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [pow_succ]; dsimp only; nlinarith⟩

@[fun_prop] theorem pow (n : ℕ) : Poly f → Poly fun l => f l ^ n
  | ⟨a, p⟩ => ⟨a * n, fun l h => pow_mul l a n ▸ Nat.pow_le_pow_left (p l h) n⟩

end Poly

open Variety

theorem exists_blocks (k : ℝ) (e : ℕ) : ∃ c : ℕ, ∀ C ≥ 2, ∃ R > 0, R ≤ 2 ^ C ^ c ∧ ∀ {K F : Type} [OpField K] [OpField F] [Consts K F] {L : Lin} [Tensor L] [Complete L]
    [Products L] [CharZero (Op L)] {n q m : ℕ} {μ δ : ℝ} (J : Type) [Fintype J] (p : Fin n → F →+* Op L) (r : Ray K F e μ δ) (d : ℕ), HardWith L k →
    Transport.Even K p → 0 < n → 0 < μ → n ≤ (C : ℕ) * μ → δ ≤ 1 → Transport.rankAt (fun f v => p v f) r.prod univ ≤ n / 4 → 4 ≤ q → q ≤ C → m ≤ C →
    Fintype.card J ≤ C → ∃ V : Fin m → Set F, (∀ j, 1 ∈ V j) ∧ (Pairwise fun i j => ∀ a ∈ V i, ∀ b ∈ V j, a ⫫ b) ∧ (∀ j, ∀ a ∈ V j, ∀ b ∈ r.V (0, 0), a ⫫ b) ∧
      (List.ofFn V).prod * r.V (0, 0) ⊆ r.prod ∧
      ∀ j, Pigeon (Transport.onGrid (s := 1) p (q * (d + 1))) (V j ×ˢ {w | ∀ i, w i ≤ d}) (fun _ : J => Bool) R (1 / C) := by
  let E (C : ℕ) := 32 * ((4 * C) ^ (e + 3)) ^ 3
  let b (C : ℕ) := 16800000 * ((E C + 1) * (8 * (C + 5) + 8)) ^ 3 * ⌈k⌉₊ ^ 3 * (26 * C) + 1
  obtain ⟨c, bound⟩ : Poly fun C => b C ^ 2 + 1 := by unfold b E; fun_prop
  refine ⟨c, fun C C2 => ⟨2 * 2 ^ b C ^ 2, by positivity, pow_succ' 2 _ ▸ Nat.pow_le_pow_right two_pos (bound C C2), ?_⟩⟩
  intro K F _ _ _ L _ _ _ _ n q m μ δ J _ p r d hard ev n0 μ0 nC δ1 few q4 qC mC JC
  classical
  obtain ⟨t, lo, hi⟩ : ∃ t, 2 * C ≤ 2 ^ (t + 1) ∧ 2 ^ (t + 1) ≤ 4 * C := ⟨Nat.log 2 C + 1, by
    have := Nat.lt_pow_succ_log_self one_lt_two C; rw [pow_succ]; simp only [Nat.succ_eq_add_one] at this; omega, by
    have := Nat.pow_log_le_self 2 (x := C) (by omega); simp only [pow_succ]; omega⟩
  have mt : m ≤ 2 ^ (t + 1) := by omega
  obtain ⟨e₁, big, e2, eC, E2⟩ : ∃ e₁, (8 * q : ℝ) ≤ 2 ^ e₁ ∧ (2 : ℝ) ^ (e + 1) ≤ 2 ^ e₁ ∧ (2 * C * 2 ^ (e * (t + 1)) : ℝ) ≤ 2 ^ e₁ ∧
      16 * (2 ^ e₁) ^ 3 * (1 + 1) ≤ E C := by
    refine ⟨(t + 1) * (e + 3), ?_, pow_le_pow_right₀ one_le_two (by nlinarith), ?_, ?_⟩
    · norm_cast; exact le_trans (by rw [pow_add]; omega) (Nat.pow_le_pow_right two_pos (i := t + 1 + 2) (by nlinarith))
    · norm_cast; grw [lo, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by nlinarith)
    · grw [pow_mul, hi]; unfold E; omega
  have : NeZero n := ⟨n0.ne'⟩
  have : NeZero q := ⟨by omega⟩
  obtain ⟨M, M2, many⟩ : ∃ M > 2, n * (q * (d + 1)) ^ 1 < 2 ^ M := ⟨n * (q * (d + 1)) ^ 1 + 3, by simp, lt_trans (by simp) Nat.lt_two_pow_self⟩
  let idx (j : Fin m) (k : Factors M) := (k.1.1 + (t + 1), (finProdFinEquiv (j, k.2)).1)
  have inj {i j a b} (h : idx i a = idx j b) : i = j ∧ a = b := by
    obtain ⟨⟨l, a⟩, l', b⟩ := a, b
    obtain rfl : l = l' := Fin.ext (Nat.add_right_cancel congr($h.1))
    simpa using finProdFinEquiv.injective (Fin.ext (Prod.mk.inj h).2)
  have apart {i j} (n : i ≠ j) : Disjoint (univ.image (idx i)) (univ.image (idx j)) :=
    disjoint_iff_ne.2 (forall_mem_image.2 fun _ _ => forall_mem_image.2 fun _ _ h => n (inj h).1)
  have zero (j t) : Disjoint (image (idx j) t) {(0, 0)} := by simp [idx]
  obtain ⟨V, mem⟩ : ∃ V : Fin m → Finset (Factors M) → Finset (Fin n → Op L), ∀ j t u, u ∈ V j t ↔ ∃ f ∈ part r (t.image (idx j)), (p · f) = u :=
    ⟨fun j t => (finite_part r (t := t.image (idx j))).toFinset.image fun f v => p v f, by simp⟩
  refine ⟨fun j => part r (univ.image (idx j)), fun _ => one_mem_part r, fun i j n => apart_part r (apart n),
    fun j => by simpa using apart_part r (zero j univ), ?_, fun j => ?_⟩
  · have (l : List (Fin m)) (h : l.Nodup) : (l.map fun j => part r (univ.image (idx j))).prod = part r (l.toFinset.biUnion fun j => univ.image (idx j)) := by
      induction l with
      | nil => rfl
      | cons j l ih =>
        rw [List.map_cons, List.prod_cons, ih h.of_cons,
          ← part_union r ((disjoint_biUnion_right ..).2 fun i m => apart (ne_of_mem_of_not_mem (List.mem_toFinset.1 m) h.notMem).symm)]; simp
    rw [List.ofFn_eq_map, this _ (List.nodup_finRange m), ← part_singleton, ← part_union r ((disjoint_biUnion_left ..).2 fun _ _ => zero ..)]; exact part_subset r
  have points : AtPoints e₁ (V j) := by
    refine ⟨fun t => (mem ..).2 ⟨1, one_mem_part r, by simp; rfl⟩, fun {t t'} d a x' b y' => ?_, fun k B size => ?_, fun t => le_trans ?_ few,
      fun t B B' h => by simpa only [rankAt_eq (mem j t)] using ev.even (finite_part r (t := t.image (idx j))) h⟩
    · obtain ⟨⟨a, x, rfl⟩, b, y, rfl⟩ := And.intro ((mem ..).1 x') ((mem ..).1 y')
      replace d := (disjoint_image (f := idx j) fun _ _ h => (inj h).2).2 d
      exact ⟨fun v w => ev.apart v w (apart_part r d a x b y), (mem ..).2 ⟨a * b, by rw [image_union, part_union r d]; exact Set.mul_mem_mul x y, by simp; rfl⟩⟩
    · obtain one | two := le_or_gt #B 1
      · obtain ⟨v, sub⟩ := card_le_one_iff_subset_singleton.1 one
        refine (mul_le_of_le_one_left (by simp) (sub_le_self _ (by positivity))).trans (rankAt_top.ge.trans (rankAt_le fun x _ =>
          mem_sup_axes one_ne_zero (mem_code ((mem ..).2 ⟨1, one_mem_part r, rfl⟩) (x v)) fun w m => by simp [mem_singleton.1 (sub m)]))
      have rich := (r.rich (l := (idx j k).1) (k := (idx j k).2) ((Fin.is_lt _).trans_le (by
        dsimp only [idx]; rw [pow_add, mul_comm]; gcongr))).trans
        (ev.rich (B := B) (r.finite (idx j k)) (card_pos.1 (by omega)) (by positivity))
      rw [← part_singleton r (idx j k), ← image_singleton (idx j), rankAt_eq (mem j _)] at rich
      have a : rankAt B (code (V j {k})) / (μ / 2 ^ (e * (idx j k).1)) ≤ 1 / 2 ^ k.1.1 := by
        have C0 : (0 : ℝ) < C := pos_of_mul_pos_left (lt_of_lt_of_le (by simpa) nC) μ0.le
        have : (#B : ℝ) ≤ 2 * (n / (2 ^ e₁) ^ (k.1.1 + 1) : ℕ) := by norm_cast; omega
        grw [Nat.cast_div_le, nC] at this; push_cast at this
        grw [rankAt_le (C := ⊤) (by simp), rankAt_top, this, pow_succ, ← mul_le_mul (pow_le_pow_left₀ (by positivity) e2 k.1.1) eC (by positivity) (by positivity)]
        exact le_of_eq (by dsimp only [idx]; field_simp; ring)
      have b : δ / 2 ^ (idx j k).1 ≤ 1 / 2 ^ k.1.1 := by gcongr <;> simp [idx]
      rw [← le_div_iff₀ (by positivity), div_eq_mul_one_div 2]; linarith
    · rw [Transport.rankAt, rk_map_eq (by simp [funext_iff])]
      exact rk_mono (mulBy_le.2 fun u m x k => let ⟨f, m, e⟩ := (mem ..).1 m; e ▸ Transport.mem_spread (ρ := fun f v => p v f) (part_subset r m) k)
  obtain ⟨X, h⟩ := points.rayValues q4 (mod_cast big) M2 many
    (le_trans (by have := e₁.lt_two_pow_self; have := Nat.le_self_pow three_ne_zero (2 ^ e₁); omega) E2) E2
  rw [show (1 / C : ℝ) = 1 / (26 * C) * (Fintype.card Bool * (1 + 2 * Fintype.card Bool * (Fintype.card Bool + 1))) by norm_num; ring]
  refine pigeon_of_matches (fun _ => .refl _) (matches_of_rate (m := C + 5) hard (fun x h => congrFun (mem_of_zsmul (C := (⊥ : L.Sub Unit)) (x := fun _ => x)
    two_ne_zero (by simpa [two_zsmul, funext_iff])) ()) h (by simp; omega) (by positivity) ?_) fun u m => ?_
  · rw [Nat.cast_pow, Real.sqrt_sq (by positivity), div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := zero_le_one.trans hard.1
    grw [Nat.le_ceil k]; norm_cast; exact Nat.le_succ _
  obtain ⟨u, k, w, le, rfl⟩ := mem_withPowers.1 m
  obtain ⟨f, l, rfl⟩ := (mem ..).1 k
  exact ⟨(f, w), ⟨l, fun i => (le i).trans (degree_le ..)⟩, rfl⟩

end FormsAsCovers.Rate.Match
