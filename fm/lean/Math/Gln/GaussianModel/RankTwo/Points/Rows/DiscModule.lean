import Gln.GaussianModel.RankTwo.Planes.Polynomials.Moebius

noncomputable section
namespace RankTwoForms.Points.Rows
open GaussianFoundations Maass Planes Filter Polynomial Finset Lin.Sub
open GaussianFoundations.Motives (Qbar)
variable {L : Lin} [Ranked L] {α κ κ' : Type} [Finite κ] [Finite κ']

theorem excess_inf_eq (X Y Z : L.Sub κ) : exc X (Y ⊓ Z) = exc X Y + exc (X ⊓ Y) Z := by simp only [excess_eq_rank_sub_rank_inf₂, inf_assoc]; ring

theorem excess_sup_eq₂ (X Y Z : L.Sub κ) : exc (X ⊔ Y) Z = exc X (Y ⊔ Z) + exc Y Z := by simp only [exc, sup_assoc]; ring

theorem excess_le_of_le_sup₂ {X Y Z : L.Sub κ} (h : X ≤ Y ⊔ Z) : exc X Z ≤ exc Y Z := sub_le_sub_right (rk_mono (sup_le h le_sup_right)) _

theorem excess_image₄ (f : L.Map κ κ') (X Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  have := f.rk_exact (X ⊓ f.preimage Y)
  rw [f.image_inf_preimage, inf_assoc, inf_of_le_right (f.preimage_mono bot_le)] at this
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]

theorem sum_exc_le_exc_inf {s : Finset α} {X : L.Sub κ} {Y Z : α → L.Sub κ} (h : ∀ j ∈ s, ∀ y ∈ Y j, ∃ x ∈ X, y - x ∈ Z j ∧ ∀ l ∈ s, l ≠ j → x ∈ Z l) :
    ∑ j ∈ s, exc (Y j) (Z j) ≤ exc X (s.inf Z) := by
  induction s using cons_induction with
  | empty => simp
  | cons j s n k =>
    rw [sum_cons, inf_cons, inf_comm, excess_inf_eq, add_comm]
    refine add_le_add (k fun j m y u => (h j (by simp [m]) y u).imp (by grind)) (excess_le_of_le_sup₂ fun y u => ?_)
    obtain ⟨x, a, b, c⟩ := h j (by simp) y u
    exact Lin.Sub.mem_sup.2 ⟨x, ⟨a, mem_finsetInf.2 (by grind)⟩, _, b, by simp⟩

theorem exc_inf_le_sum₂ (s : Finset α) (X : L.Sub κ) (Z : α → L.Sub κ) : exc X (s.inf Z) ≤ ∑ j ∈ s, exc X (Z j) := by
  induction s using cons_induction with
  | empty => simp [exc]
  | cons j s n k => rw [sum_cons, inf_cons]; grw [excess_inf_le₂, k]

theorem exc_sup_le_exc_sup_add {π : L.Map κ κ} (c : ∀ X, π.image X ≤ X) {P Y Z U V K : L.Sub κ} (y : Y ⊔ Z ⊔ K ≤ P) (z : π.image Y ≤ Z) (u : K ≤ U) (v : K ≤ V) :
    exc Y (Z ⊔ V) ≤ exc Y (Z ⊔ U) + (rk (P ⊓ π.ker ⊓ U) - exc K π.range) := by
  let X := U ⊓ (Y ⊔ Z ⊔ K)
  have k : K ≤ X := le_inf u le_sup_right
  have a : exc Y (Z ⊔ X) = exc Y (Z ⊔ U) := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← sup_inf_assoc_of_le U (le_sup_of_le_left le_sup_right), inf_comm (Z ⊔ U), ← inf_assoc,
      inf_of_le_left (le_sup_of_le_left le_sup_left : Y ≤ Y ⊔ Z ⊔ K)]
  have b : π.image X ⊔ K ≤ Z ⊔ V := sup_le ((π.image_mono inf_le_right).trans (by
    rw [π.image_sup, π.image_sup]; exact sup_le_sup (sup_le z (c Z)) ((c K).trans v))) (le_sup_of_le_right v)
  have d := excess_sup_le₂ Z X (Z ⊔ V)
  have e := excess_mono₃ (le_refl X) b
  have f : exc K π.range ≤ rk (K ⊔ π.image X) - _ := excess_mono₃ le_rfl (π.image_mono le_top)
  have g : rk (X ⊓ π.ker) ≤ rk (P ⊓ π.ker ⊓ U) := rk_mono fun x m => ⟨⟨y m.1.2, m.2⟩, m.1.1⟩
  rw [excess_eq_zero₂.2 (le_sup_left : Z ≤ _)] at d
  rw [excess_of_ge₂ (sup_le (c X) k), sup_comm _ K] at e
  linarith [excess_triangle₄ Y (Z ⊔ X) (Z ⊔ V), π.rk_exact X]

variable {τ : Scale} {R : (τ → Qbar) → Prop} {Q : Width τ} (𝒜 : Acts Q R L) {t v ε θ : ℝ} {a b z : Qbar} {s : Finset α} {c c' : α → Qbar}
  {A : α → L.Sub Unit} {Y Z : L.Sub Unit}

variable (κ) in
def zeros (ε : ℝ) (s : Finset α) (c : α → Qbar) (A : α → L.Sub Unit) : L.Sub κ := s.inf fun j => (𝒜.jet κ (c j) ε).preimage ((A j).pow κ)

omit [Ranked L] in
theorem mem_zeros {x} : x ∈ zeros κ 𝒜 ε s c A ↔ ∀ j ∈ s, 𝒜.jet κ (c j) ε x ∈ (A j).pow κ := by simp only [zeros, mem_finsetInf, Lin.Map.mem_preimage]

structure InDisc (a : Qbar) (θ : ℝ) (z : Qbar) : Prop where
  powers : Powers R z
  kills : 𝒜.Kills fun i => (z - a) ^ Q.len θ i

variable [PolyClosed R] [Q.Linear] {𝒜}

theorem sub_rem_mem (p : Powers R a) (e : 0 ≤ ε) (o : 0 ≤ θ) (h : ∀ j ∈ s, InDisc 𝒜 a θ (c j)) (x) :
    x - 𝒜.rem κ (Q.root a (ε + θ)) x ∈ zeros κ 𝒜 ε s c A := (mem_zeros 𝒜).2 fun j m => by
  rw [map_sub, 𝒜.jet_eq_rem (h j m).1 e, 𝒜.jet_eq_rem (h j m).1 e, 𝒜.rem_root_of_kills p (h j m).1 e o (h j m).2, sub_self]; exact zero_mem _

theorem ker_rem_le (p : Powers R a) (e : 0 ≤ ε) (o : 0 ≤ θ) (h : ∀ j ∈ s, InDisc 𝒜 a θ (c j)) : (𝒜.rem κ (Q.root a (ε + θ))).ker ≤ zeros κ 𝒜 ε s c A :=
  fun x m => by simpa [Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 m)] using sub_rem_mem (A := A) p e o h x

theorem excess_le_of_ker_le (p : Powers R a) (o : 0 ≤ t) {X X' : L.Sub κ} (h : (𝒜.rem κ (Q.root a t)).ker ≤ X') : exc X X' ≤ t := by
  refine (excess_mono₃ le_rfl h).trans ?_
  rw [← Lin.Map.rk_image]
  exact (rk_mono (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (𝒜.rem_mem_polys (.root p o) x))).trans ((𝒜.rk_polys_eq_min o).trans_le inf_le_left)

theorem excess_zeros_le (p : Powers R a) (e : 0 ≤ ε) (o : 0 ≤ θ) (h : ∀ j ∈ s, InDisc 𝒜 a θ (c j)) (X X' : L.Sub κ) :
    exc X (X' ⊔ zeros κ 𝒜 ε s c A) ≤ ε + θ := excess_le_of_ker_le p (add_nonneg e o) (le_sup_of_le_right (ker_rem_le p e o h))

theorem oper_oper_id {μ : Type} [Finite μ] {T x} (h : IsOper R T) (m : x ∈ 𝒜.polys κ t) (o : 0 ≤ t) (l : t ≤ Nat.card κ') :
    𝒜.oper κ' μ T (𝒜.oper κ κ' (fun _ p => p) x) = 𝒜.oper κ μ T x := 𝒜.oper_oper_on h .id m (Q.ratio_len o) (Q.ratio_len o) (by simp) l

theorem jet_oper_id {x} (p : Powers R z) (m : x ∈ 𝒜.polys κ t) (o : 0 ≤ t) (l : t ≤ Nat.card κ') :
    𝒜.jet κ' z ε (𝒜.oper κ κ' (fun _ p => p) x) = 𝒜.oper κ κ' (fun _ p => p) (𝒜.jet κ z ε x) := by
  rw [𝒜.oper_jet .id p, Acts.jet, oper_oper_id (.jet p _) m o l]

section
variable {m : τ → Qbar[X]} {g h : Matrix (Fin 2) (Fin 2) Qbar}

variable (𝒜 κ κ') in
@[irreducible] def carry (m : τ → Qbar[X]) (t : ℝ) (g : Matrix (Fin 2) (Fin 2) Qbar) : L.Map κ κ' :=
  (𝒜.oper κ κ' fun _ p => p).comp ((𝒜.moebius κ t g).comp (𝒜.rem κ m))

omit [Ranked L] [PolyClosed R] [Q.Linear] in
theorem carry_apply (x) : carry κ κ' 𝒜 m t g x = 𝒜.oper κ κ' (fun _ p => p) (𝒜.moebius κ t g (𝒜.rem κ m x)) := by
  rw [carry, Lin.Map.comp_apply, Lin.Map.comp_apply]

theorem jet_rem_of_dvd (q : IsMonic R Q m t) (p : Powers R b) (e : 0 ≤ ε) (d : ∀ i, Q.root b ε i ∣ m i) (x) : 𝒜.jet κ b ε (𝒜.rem κ m x) = 𝒜.jet κ b ε x := by
  rw [𝒜.jet_eq_rem p e, 𝒜.rem_rem (.root p e) q (.of_forall d), ← 𝒜.jet_eq_rem p e]

variable (q : IsMonic R Q m t) (pg : ∀ a b, Powers R (g a b))
include q pg

theorem carry_mem (y : 𝒜.Stable Y) {x} (u : x ∈ Y.pow κ) : carry κ κ' 𝒜 m t g x ∈ Y.pow κ' := by
  rw [carry_apply]; exact 𝒜.oper_mem .id y (𝒜.oper_mem (.moebius pg (Q.short_len _)) y (𝒜.oper_mem q.rem y u))

variable (i : h * g = 1) (l : t ≤ Nat.card κ) (l' : t ≤ Nat.card κ')
include i l l'

theorem exists_carry (ph : ∀ a b, Powers R (h a b)) (s : 𝒜.Stable Y) {y} (n : y ∈ 𝒜.polys κ' t) (u : y ∈ Y.pow κ') :
    y ∈ (carry κ κ' 𝒜 m t g).image (Y.pow κ) := by
  have k := 𝒜.oper_mem_of_le (κ' := κ) .id (fun _ _ => le_rfl) q.nonneg n
  refine Lin.Map.mem_image.2 ⟨𝒜.moebius κ t h (𝒜.oper κ' κ (fun _ p => p) y), 𝒜.oper_mem (.moebius ph (Q.short_len _)) s (𝒜.oper_mem .id s u), ?_⟩
  rw [carry_apply, 𝒜.rem_of_mem q (𝒜.moebius_mem_polys ph q.nonneg k), 𝒜.moebius_inv ph q.nonneg l pg i k, oper_oper_id .id n q.nonneg l, 𝒜.oper_id,
    Lin.Map.one_apply]

theorem jet_carry_mem (pa : Powers R a) (pb : Powers R b) (r : g 0 0 * a + g 0 1 = b * (g 1 0 * a + g 1 1)) (e : 0 ≤ ε)
    (s : 𝒜.Stable Y) {x} (u : 𝒜.jet κ b ε (𝒜.rem κ m x) ∈ Y.pow κ) : 𝒜.jet κ' a ε (carry κ κ' 𝒜 m t g x) ∈ Y.pow κ' := by
  rw [carry_apply, jet_oper_id pa (𝒜.moebius_mem_polys pg q.nonneg (𝒜.rem_mem_polys q x)) q.nonneg l']
  exact 𝒜.oper_mem .id s (𝒜.jet_moebius_mem pg q.nonneg l pa pb r e (Matrix.det_ne_zero_of_left_inverse i) (𝒜.rem_mem_polys q x) s u)

end

theorem excess_zeros_moebius {g h : Matrix (Fin 2) (Fin 2) Qbar} (pg : ∀ a b, Powers R (g a b)) (ph : ∀ a b, Powers R (h a b)) (i : h * g = 1)
    (pa : Powers R a) (pb : Powers R b) (e : 0 ≤ ε) (o : 0 ≤ θ) (l : ε + θ ≤ Nat.card κ) (l' : ε + θ ≤ Nat.card κ')
    (d : ∀ j ∈ s, InDisc 𝒜 a θ (c j)) (d' : ∀ j ∈ s, InDisc 𝒜 b θ (c' j)) (m : ∀ j ∈ s, g 0 0 * c j + g 0 1 = c' j * (g 1 0 * c j + g 1 1))
    (sa : ∀ j, 𝒜.Stable (A j)) (sy : 𝒜.Stable Y) (sz : 𝒜.Stable Z) :
    exc (Y.pow κ) (Z.pow κ ⊔ zeros κ 𝒜 ε s c A) ≤ exc (Y.pow κ') (Z.pow κ' ⊔ zeros κ' 𝒜 ε s c' A) := by
  have t := add_nonneg e o
  have qa := IsMonic.root (Q := Q) pa t; have qb := IsMonic.root (Q := Q) pb t
  refine (excess_le_of_le_sup₂ fun y u => Lin.Sub.mem_sup.2 ⟨_, exists_carry qb pg i l' l ph sy (𝒜.rem_mem_polys qa y) (𝒜.oper_mem qa.rem sy u), _,
    le_sup_right (a := Z.pow κ) (sub_rem_mem pa e o d y), add_sub_cancel ..⟩).trans ((excess_image₄ ..).trans_le (excess_mono₃ le_rfl (sup_le ?_ ?_)))
  · exact fun x u => Lin.Map.mem_preimage.2 (le_sup_left (a := Z.pow κ) (carry_mem qb pg sz u))
  · exact fun x u => Lin.Map.mem_preimage.2 (le_sup_right (a := Z.pow κ) ((mem_zeros 𝒜).2 fun j n =>
      jet_carry_mem qb pg i l' l (d j n).1 (d' j n).1 (m j n) e (sa j) (by simpa using (mem_zeros 𝒜).1 (sub_mem u (sub_rem_mem pb e o d' x)) j n)))

theorem excess_chineseRemainder {V : α → L.Sub κ} (p : ∀ j ∈ s, Powers R (c j)) (d : (s : Set α).Pairwise fun j k => Distinct R (c j) (c k)) (o : 0 ≤ t)
    (l : #s * t ≤ v) (l' : v ≤ Nat.card κ) (h : ∀ j ∈ s, (𝒜.rem κ (Q.root (c j) t)).ker ≤ V j) (y : 𝒜.Stable Y) :
    exc (𝒜.polys κ v ⊓ Y.pow κ) (s.inf V) = ∑ j ∈ s, exc (Y.pow κ) (V j) := by
  classical
  refine ((excess_mono₃ inf_le_right le_rfl).trans (exc_inf_le_sum₂ ..)).antisymm (sum_exc_le_exc_inf fun j m u n => ?_)
  obtain ⟨x, a, b, k⟩ := 𝒜.exists_rem_eq (κ := κ) (fun j n => .root (p j n) o) (fun j n k n' e => .root (p j n) (p k n') (d n n' e))
    (by simpa using l.trans l') fun k => if k = j then u else 0
  exact ⟨x, ⟨𝒜.polys_mono (by simpa using l) a, k Y y fun _ _ => by split; exacts [n, zero_mem _]⟩, h j m (by simp [b j m]),
    fun k m e => h k m (by simp [b k m, e])⟩

theorem image_jet (p : Powers R z) (e : 0 ≤ ε) (y : 𝒜.Stable Y) : (𝒜.jet κ z ε).image (Y.pow κ) = 𝒜.polys κ ε ⊓ Y.pow κ := by
  refine le_antisymm (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 ⟨𝒜.jet_mem_polys p .., 𝒜.jet_mem p _ y m⟩) fun x m =>
    Lin.Map.mem_image.2 ⟨𝒜.affine κ 1 (-z) x, 𝒜.oper_mem (.affine .one p.neg) y m.2, ?_⟩
  simpa [𝒜.jet_eq p, 𝒜.affine_affine .one p .one p.neg] using 𝒜.mem_polys.1 m.1

end RankTwoForms.Points.Rows
