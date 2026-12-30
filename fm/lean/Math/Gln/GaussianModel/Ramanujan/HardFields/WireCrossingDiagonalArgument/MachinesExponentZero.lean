import Gln.GaussianModel.Ramanujan.HardFields.WireCrossingDiagonalArgument.IntegerWeights
import Gln.GaussianModel.Foundations.PlanarCrossing.Drawing.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Circuit.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.SortingNetworks.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Packing.Main

open Classical Finset Filter GaussianFoundations.Seed

namespace RamanujanBound.HardFields.Seed

open Pack Setup in
lemma value_routingSystem {K : ℕ} {P : Setup K} {x : ℕ → ℕ} (hx : P.S.Small P.h P.V x) (hW : WholeAt P.S P.h x) :
    Post.value {P.routingSystem with share := fun _ => 0} P.h (P.V * P.h) x = P.S.value P.h x := by
  trans P.routingSystem.value P.h (P.V * P.h) x
  swap
  · rw [Setup.value_routingSystem hx, System.value, finsum_mem_eq_finite_toFinset_sum _ (P.runs_finite x), filter_true_of_mem]
    exact fun R hR => (hW R (by simpa using hR)).trans_le (Int.natCast_nonneg _)
  refine sum_congr rfl fun a _ => if_ctx_congr Iff.rfl (fun ha => prod_congr rfl fun i _ => ?_) fun _ => rfl
  let G (i : ℕ) : ℕ → ℕ := fld P.W (if h : i < 2 ^ P.h then a ⟨i, h⟩ else 0)
  have hG (i : Fin (2 ^ P.h)) : G i = fld P.W (a i) := by simp [G]
  let f o := G (o / P.V) (6 + o % P.V)
  have hf : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j) := fun i hi j hj => by
    simp only [f]
    rw [Nat.mul_add_mod_of_lt hj, add_comm (i * P.V), Nat.add_mul_div_right _ _ P.V_pos, Nat.div_eq_of_lt hj, zero_add]
  obtain ⟨hs, H, hR, -⟩ := (accepts_iff (x := x) hf).1
    ⟨fun i hi => by rw [hG ⟨i, hi⟩]; exact of_decide_eq_true (ha.1 ⟨i, hi⟩), by
      rw [sum_range, sum_range]; simp only [hG]; exact ha.2⟩
  have e := (diff_eq (j := 0) H (by have := P.h_ge; omega) hR.2.1).symm.trans (hW _ hR)
  have : fld P.W (a i) 4 = 0 := by rw [← hG, hs i i.2 4 (by omega)]; simp [state, Int.natCast_eq_zero.1 e]
  exact congrArg (fun n : ℕ => (-1 : ℝ) ^ P.routingSystem.sign (a i) * 2⁻¹ ^ n)
    (show 0 = min P.T (fld P.W (a i) 4) by omega)

theorem pack (K : ℕ) : ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n B : ℕ) (S : System), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h → B ≤ K →
    S.Fits h n K (h ^ B) → ∃ M : Post, M.Fits h n K' ∧ (∀ a, M.share a = 0) ∧
      ∀ x, S.Small h (h ^ B) x → WholeAt S h x → M.value h (h ^ (B + 1)) x = S.value h x := by
  obtain ⟨K', hK', h0⟩ := ((Pack.routingSystem_fits K).and (Circ.eventually_fast (I := Pack.Setup K) Pack.Setup.h Pack.Setup.n
    (fun p => by linarith [p.n_ge]) (fun _ _ _ _ => 0) fun _ _ _ _ _ _ _ _ _ _ => .const 0)).exists
  refine ⟨K', ?_⟩
  filter_upwards [eventually_ge_atTop 4, (tendsto_pow_atTop_atTop_of_one_lt (show 1 < 16 by omega)).eventually
    (Round.eventually_le_two_pow 1 K)] with t ht hK h n B S e hn hh hB hS
  rw [one_mul, ← e] at hK
  have h16 : 16 ≤ n := (Nat.pow_le_pow_right two_pos ht).trans hn
  have hV : h ^ B ≤ h ^ K := Nat.pow_le_pow_right (by omega) hB
  let P : Pack.Setup K := ⟨S, h, n, h ^ B, hS, by omega, h16, hh, Nat.pow_pos (by omega), hV, hV.trans hK⟩
  have f := hK' P
  exact ⟨{P.routingSystem with share := fun _ => 0}, ⟨⟨f.1.1, fun _ => Nat.zero_le _, f.1.3, h0 P⟩, f.2, f.3, f.4, f.5, f.6⟩,
    fun _ => rfl, fun _ => value_routingSystem (P := P)⟩

open Sorting in
theorem sort (K : ℕ) : ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n B : ℕ) (M : Post), h = 16 ^ t → 2 ^ t ≤ n → B ≤ K →
    M.Fits h n K → (∀ a, M.share a = 0) → ∃ M' : Machine, M'.Fits h n K' ∧ (∀ a, M'.share a = 0) ∧
      ∀ x, M'.value h (h ^ (B + 10)) x = M.value h (h ^ B) x := by
  obtain ⟨K', hK'⟩ := (Par.eventually_fits K).exists
  refine ⟨K', ?_⟩
  filter_upwards [eventually_gt_atTop K] with t ht h n B M hh hn hB hM h0
  have e : 2 ^ (4 * t * B) = h ^ B := by rw [hh, pow_mul, pow_mul]; rfl
  have h16 : 16 ≤ h := hh ▸ Nat.le_self_pow (by omega) 16
  have h2 : 2 * t ≤ 2 ^ t := Nat.mul_le_pow (by norm_num) t
  have hβ : 4 * t * B ≤ h := calc
    _ ≤ 2 * t * (2 * t) := by nlinarith
    _ ≤ 2 ^ t * 2 ^ t := by gcongr
    _ ≤ h := by rw [hh, ← mul_pow]; gcongr; norm_num
  have hR : 2 * (h + 4 * t * B) ^ 2 + 2 ≤ h ^ 4 := calc
    _ ≤ 2 * (h + h) ^ 2 + 2 := by gcongr
    _ ≤ 16 ^ 2 * h ^ 2 := by nlinarith
    _ ≤ h ^ 2 * h ^ 2 := by gcongr
    _ = _ := by ring
  refine ⟨_, hK' ⟨h, n, 4 * t * B, M, by omega, e ▸ Nat.pow_le_pow_right (by omega) hB, hM⟩ (by dsimp only; omega),
    fun _ => h0 _, fun x => ?_⟩
  have := value_deliver (by omega) hR hM.send_lt hM.recv_lt x
  rwa [e, show h ^ 6 * (h ^ B * h ^ 4) = h ^ (B + 10) by ring] at this

open Circ

variable {M : Machine} {h w w' : ℕ} {more : Bool} {x : ℕ → ℕ}

lemma sum_nodeWeight (hh : 1 ≤ h) (hw : w < w') (h0 : ∀ a, M.share a = 0) :
    ∑ y : Setting h w', ∏ i, ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len),
      2 ^ expo M h (legNumber x y i) a f * nodeWeight M h w w' more (legNumber x y i) a f =
      M.value h w x + more.toNat := by
  have e (y : Setting h w') (i a f) : (2 : ℝ) ^ expo M h (legNumber x y i) a f =
      if f = 1 then if i = 0 then 2 else 1 else 1 := by
    simp [expo, legNumber_mod, Sorting.input_mod, h0]
  simp only [e, Fintype.prod_sum, prod_mul_distrib]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset (Setting h w'))), ← mul_sum, sum_settings hh hw]
  rw [Fintype.sum_eq_add 0 1 fun e => by simpa using congrFun e 0]
  · congr 1
    · simp [Machine.value, Fintype.prod_ite_zero]; congr!
    · rw [Fintype.sum_eq_single 0]
      · cases more <;> simp
      · intro a ha
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
        exact prod_eq_zero (mem_univ i) (by simp [show a i ≠ 0 from hi])
  intro f hf
  refine mul_eq_zero_of_right _ (sum_eq_zero fun a _ => ?_)
  obtain ⟨i, hi⟩ : ∃ i, f (neighbour i 0) ≠ f i := by
    by_contra! H
    have (k) (hk : k < 2 ^ h) : f ⟨k, hk⟩ = f 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [← ih (by omega), ← H ⟨k, _⟩]; simp [neighbour, Nat.mod_eq_of_lt hk]
    rcases (by omega : f 0 = 0 ∨ f 0 = 1) with e | e
    exacts [hf.1 (funext fun i => (this i i.2).trans e), hf.2 (funext fun i => (this i i.2).trans e)]
  exact prod_eq_zero (mem_univ i) (ite_eq_right (by omega))

lemma sum_accepts {L X : ℕ} (h0 : ∀ a, M.share a = 0) (h1 : 1 ≤ L) (hL : M.len ≤ L) (hX : X < 2 ^ numLegs h w') :
    ∑ τ : Fin 2 × Fin 2,
      (∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if Accepts M h w w' more τ.1 τ.2 X a f then 1 else 0 : ℕ) *
        weight (tagCounter 0 τ.2) =
      ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), 2 ^ expo M h X a f * nodeWeight M h w w' more X a f := by
  have ext {A : ℕ} (hA : A ≤ 2 ^ L) (g : ℕ → ℝ) : ∑ a : Fin A, g a = ∑ a ∈ range (2 ^ L), if a ∈ range A then g a else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 (range_mono hA), sum_range]
  rw [ext (A := 2) (Nat.pow_le_pow_right two_pos h1)
    fun f => ∑ a : Fin (2 ^ M.len), 2 ^ expo M h X a f * nodeWeight M h w w' more X a f]
  simp only [Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  split <;> rename_i hf
  swap; · simp [Accepts, -mem_range, hf]
  rw [ext (Nat.pow_le_pow_right two_pos hL) fun a => 2 ^ expo M h X a f * nodeWeight M h w w' more X a f, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single ((⟨expo M h X a f, by have := h0 a; unfold expo; split_ifs <;> omega⟩,
    ⟨parity M a f, by unfold parity; split <;> omega⟩) : Fin 2 × Fin 2)]
  · rw [weight, ite_eq_left (tagCounter_nonneg _ _), nodeWeight, mul_ite, mul_zero, ← ite_and, mul_left_comm (2 ^ _)]
    simp [Accepts, hX, -mem_range, hf, tagCounter]
  · intro τ hτ
    rw [ite_eq_right fun e => hτ (Prod.ext (Fin.ext e.2.1.symm) (Fin.ext e.2.2.1.symm))]; simp

lemma exists_eq_sum_prod_of_plane_networks {Tag : Type} [Fintype Tag] (s : Tag → Fin 2) {N : Tag → List ℕ → ℕ} {r n m k : ℕ}
    (hb : 1 ≤ numLegs h w) (hm : 2 ≤ m) (hN : ∀ τ, Plane m k (numLegs h w) (N τ)) (hk : k ≤ 2 ^ r)
    (hn : Fintype.card Tag * k * m ^ 3 ≤ 2 ^ n) (hr : 2 ≤ r) :
    ∃ P : CountedTileSet, P.Fits (numLegs h w) r n ∧ Whole P ∧ ∀ x, P.value h w x = ∑ y : Setting h w, ∏ i, ∑ τ,
      N τ ((List.range (numLegs h w)).map fun k => (nodeBits x y i k).toNat) * weight (tagCounter 0 (s τ)) := by
  have len (s) : ((Circ.single (numLegs h w)).ports s).length = numLegs h w := (List.length_map _).trans List.length_range
  obtain ⟨P, c, hg, ht, hc, hd, -, hv⟩ := Draw.draw (Circ.single (numLegs h w)) _ 1 2 m k Tag (fun _ => ())
    (fun τ => tagCounter 0 (s τ)) (fun _ => k) N hb le_rfl hm (single_good hb) (single_tight hb)
    fun τ => ⟨le_rfl, (len _).symm ▸ hN τ⟩
  have key (t j) : c t j = 0 ∨ j = 1 ∧ c t j = 1 := by
    rcases (hd t).2 with e | ⟨τ, e⟩ <;> rw [e]
    exacts [.inl rfl, by unfold tagCounter; split_ifs <;> omega]
  refine ⟨⟨P, c, 0⟩, ⟨fun x R hR => ⟨(hg x R hR).1.trans (by simpa), (hg x R hR).2⟩, ht, fun t => (hd t).1, hc.trans hn,
    fun t j => ?_, by simp, fun t j hj => (key t j).resolve_right (by omega), by simp⟩,
    ⟨fun t => (key t 0).resolve_right (by omega), rfl⟩, fun x => ?_⟩
  · rcases key t j with e | ⟨-, e⟩ <;> simp [e, one_le_pow₀]
  rw [Round.value_eq (P := ⟨P, c, 0⟩) hg, Round.frameSum, map_sum]
  refine sum_congr rfl fun y _ => ?_
  have hv (x) : P.total (legWords (numLegs h w) x) (fun t => mono (c t)) =
      ∑ τ, N τ ((List.range (numLegs h w)).map fun k => (x k).toNat) • mono (tagCounter 0 (s τ)) :=
    (hv x).trans ((single_contraction hb _ x).trans (sum_congr rfl fun _ _ => ite_eq_left rfl))
  simp only [hv, Fintype.prod_sum, map_sum, Finset.prod_smul, Round.prod_mono, map_nsmul,
    Round.eval_mono, smul_zero, zero_add, weight_sum _ fun _ => tagCounter_nonneg _ _]
  simp [prod_mul_distrib]

private structure Node (K : ℕ) where
  (h n w w' e s : ℕ)
  M : Machine
  more : Bool
  hn : 2 ≤ n
  hM : M.Fits h n K
  le : w ≤ h ^ K ∧ w' ≤ h ^ K ∧ e ≤ h ^ K ∧ s ≤ h ^ K

private lemma fast_accepts (K : ℕ) : ∀ᶠ K' in atTop, ∀ p : Node K,
    Fast p.h p.n K' fun X a f => if Accepts p.M p.h p.w p.w' p.more p.e p.s X a f then 1 else 0 :=
  eventually_fast Node.h Node.n Node.hn _ fun Ω _ P X a f hP hX ha hf => by
    have := hP.short Node.w K (·.le.1)
    have := hP.short Node.w' K (·.le.2.1)
    have := hP.short Node.e K (·.le.2.2.1)
    have := hP.short Node.s K (·.le.2.2.2)
    have := hP.short (·.M.len) K (·.hM.guess.len_le)
    have := hP.call₁ (·.M.sign) (·.hM.guess.sign) ha
    have := hP.call₁ (·.M.share) (·.hM.guess.share) ha
    have ok {u z : Ω → ℕ} (hu : Easy u) (hz : Easy z) : Test fun ω => (P ω).M.ok (u ω) (a ω) (z ω) = true :=
      .of_toNat (hP.call _ (·.hM.ok) hu ha hz)
    refine .ite ?_ (.const 1) (.const 0)
    simp only [Accepts, numLegs, expo, parity, Says, NodeAcceptsInput, mem_range]
    easy [ok]

theorem machine (K : ℕ) : ∃ K' : ℕ, ∀ᶠ t : ℕ in atTop, ∀ (h n w w' : ℕ) (M : Machine) (more : Bool), h = 16 ^ t →
    2 ^ t ≤ n → w < w' → w' ≤ h ^ K → M.Fits h n K → (∀ a, M.share a = 0) →
    ∃ P : CountedTileSet, P.Fits (numLegs h w') (K' * t) (K' * n) ∧ Whole P ∧ ∀ x, P.value h w' x = M.value h w x + more.toNat := by
  obtain ⟨A, hA, hA1⟩ := ((fast_accepts K).and (eventually_ge_atTop 1)).exists
  refine ⟨8 * (K + 4) * A + 22, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht h n w w' M more eh hn hw hw' hM h0
  have h2 : 2 ≤ h := eh ▸ le_trans (by simp) (Nat.le_self_pow (by omega) 16)
  have htn : t < n := Nat.lt_two_pow_self.trans_le hn
  have hp {i j : ℕ} (e : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right (by omega) e
  have hT : 1 ≤ h ^ K := hp K.zero_le
  have hL : h ≤ h ^ (K + 4) := Nat.le_self_pow (by omega) _
  have hb : 1 ≤ numLegs h w' := (hp (Nat.zero_le 3)).trans (Nat.le_add_right _ _)
  have hbL : numLegs h w' ≤ h ^ (K + 4) := calc
    _ ≤ h ^ 3 + h * h * h ^ K := by unfold numLegs; gcongr
    _ ≤ h ^ (K + 3) + h ^ (K + 3) := add_le_add (hp (by omega)) (le_of_eq_of_le (by ring) (hp (K + 2).le_succ))
    _ ≤ _ := by rw [← mul_two, pow_succ h (K + 3)]; gcongr
  choose N hN e using fun τ : Fin 2 × Fin 2 => fast_plane (ok := Accepts M h w w' more τ.1 τ.2)
    (hA ⟨h, n, w, w', τ.1, τ.2, M, more, by omega, hM, by omega⟩) hL (h2.trans hL) hb hbL fun _ _ _ e => e.1
  have eh : h = 2 ^ (4 * t) := by rw [eh, pow_mul]; rfl
  have hk : 4 * (4 * h ^ (K + 4) + (h ^ (K + 4)) ^ A + 2) ^ 2 ≤ 2 ^ (8 * (K + 4) * A * t + 8) := calc
    _ ≤ 4 * (8 * (h ^ (K + 4)) ^ A) ^ 2 := by have := Nat.le_self_pow (n := A) (by omega) (h ^ (K + 4)); gcongr; omega
    _ = _ := by rw [eh]; ring
  generalize 8 * (K + 4) * A = C at hk ⊢
  obtain ⟨P, hP, hW, hv⟩ := exists_eq_sum_prod_of_plane_networks (r := (C + 22) * t) (n := (C + 22) * n) Prod.snd hb
    (Nat.le_self_pow (by omega) 2) hN (hk.trans (Nat.pow_le_pow_right two_pos (by linarith only [ht])))
    (calc _ ≤ 4 * 2 ^ (C * t + 8) * (2 ^ (n + 3)) ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by simp) hk)
      _ = 2 ^ (C * t + 3 * n + 19) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by linarith only [Nat.mul_le_mul_left C htn.le, ht, htn]))
    (by linarith only [ht, Nat.zero_le (C * t)])
  refine ⟨P, hP, hW, fun x => ?_⟩
  rw [hv, ← sum_nodeWeight (by omega) hw h0]
  simp only [e]
  exact sum_congr rfl fun y _ => prod_congr rfl fun i _ => sum_accepts h0 (by omega)
    (hM.guess.len_le.trans (hp (by omega))) (Nat.ofBits_lt_two_pow _)

end RamanujanBound.HardFields.Seed
