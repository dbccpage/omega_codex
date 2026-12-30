import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.PolynomialLimit

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology MulOpposite Model Matrix

local notation "I" => ℕ × ℕ × ℕ

variable {K F α β : Type} [OpField K] [OpField F] [Consts K F] [Fintype α] [Fintype β] {u v w v' w' : ℝ × ℝ} {δ : ℝ} {T : Set Site}

theorem exists_moved {J : Site ↪ Site} {x : K} (h : Lies (J '' T) x) : ∃ c, Lies T c ∧ move J c = x := by
  obtain ⟨U, l, c, o⟩ := h.exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend (c.preimage J.injective) J.injective.injOn
  have k : Lies (J ⁻¹' U) (g⁻¹ • x) := (o.image g⁻¹).mono <| Set.image_subset_iff.2 fun t m => by
    obtain ⟨t, -, rfl⟩ := l m
    rw [Set.mem_preimage, ← e t m]; simpa
  exact ⟨_, k.mono fun _ m => J.injective.mem_set_image.1 (l m), (move_eq _ k e).trans (smul_inv_smul ..)⟩

variable (K F) in
structure Twin extends Pads K F where
  m : I → ℕ
  V' : I → ℝ × ℝ → K
  E' (q : I) : Fin (m q) → Fin (n q) → F
  U (q : I) : Fin (m q) → Fin (n q) → K
  γ : 𝔖
  (A B : Set Site)
  countable : A.Countable
  disjoint : Disjoint A B
  lies_V (q : I) (v) : Lies A (V q v)
  lies_E (q : I) (l) : Lies A (E q l)
  lies_V' (q : I) (v) : Lies B (V' q v)
  lies_E' (q : I) (j l) : Lies B (E' q j l)
  lies_U (q : I) (j l) : Lies B (U q j l)
  mul_self : γ * γ = 1
  smul_cut (q : I) (v) : γ • toPads.cut q v = ev (V' q v)
  fix : ∀ t ∉ A ∪ B, γ (TestsBoundedBy.even t) = TestsBoundedBy.even t
  moves {x : K} : Lies (TestsBoundedBy.even '' B)ᶜ x → ∃ a, Lies Aᶜ a ∧ γ • x = ev a
  one : mk₃ (fun q => ∑ j, ∑ l, E' q j l * emb K F (U q j l)) = 1
  low {δ : ℝ} : 0 < δ → ∀ᶠ q in tripleUltrafilter, ∀ j l, V' q (δ, δ) * U q j l = U q j l

def Pads.IsPoly (S : Pads K F) (v : ℝ × ℝ) (z : Up F) : Prop := ∀ ⦃w x⦄, x ∈ S.upTo w → z • x ∈ S.upTo (v + w)

namespace Pads.IsPoly
variable {S : Pads K F} {y z : Up F}

theorem mem (h : S.IsPoly v z) {x} (m : x ∈ S.O w) : z • x ∈ S.O (v + w) := 
  S.mem_O.2 ((S.mem_O.1 m).imp fun _ m => ⟨m.1, by rw [add_sub_assoc]; exact h m.2⟩)
theorem mono (h : S.IsPoly v z) (l : v ≤ w) : S.IsPoly w z := fun _ _ m => S.upTo_mono (add_le_add l le_rfl) (h m)
theorem zero : S.IsPoly v 0 := fun _ _ _ => by rw [zero_smul]; exact zero_mem _
theorem one : S.IsPoly 0 1 := fun _ _ m => by rwa [one_smul, zero_add]
theorem add (h : S.IsPoly v y) (k : S.IsPoly v z) : S.IsPoly v (y + z) := fun _ _ m => by rw [add_smul]; exact add_mem (h m) (k m)
theorem neg (h : S.IsPoly v z) : S.IsPoly v (-z) := fun _ _ m => by rw [neg_smul]; exact neg_mem (h m)
theorem mul (h : S.IsPoly v y) (k : S.IsPoly w z) : S.IsPoly (v + w) (y * z) := fun _ _ m => by rw [mul_smul, add_assoc]; exact h (k m)

end Pads.IsPoly

namespace Twin
variable (S : Twin K F)

abbrev Pairs : Type := ∀ q, Fin (S.m q) → Fin (S.n q) → Fin (S.n q) → K

def HasPair (v w : ℝ × ℝ) (d : S.Pairs) : Prop := ∀ q j a b, ev (S.V' q v) * d q j a b = d q j a b ∧ S.cut q w * d q j a b = d q j a b

def both : S.Pairs →+ AmbientSpace K F := .mk' (fun d => vec K fun q => ∑ j, ∑ a, ev (S.E' q j a) * comb K (ev <| S.E q ·) (d q j a)) fun _ _ => by
  rw [← map_add]; exact congrArg _ (funext fun _ => by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib])

theorem both_apply (d) : S.both d = vec K fun q => ∑ j, ∑ a, ev (S.E' q j a) * comb K (ev <| S.E q ·) (d q j a) := rfl

def swap : S.Pairs →+ S.Pairs := .mk' (fun d q j a b => S.γ • d q j b a) fun _ _ => by ext; simp

@[simp] theorem swap_apply (d q j a b) : S.swap d q j a b = S.γ • d q j b a := rfl
@[simp] theorem smul_smul {X : Type} [MulAction 𝔖 X] (x : X) : S.γ • S.γ • x = x := by rw [← mul_smul, S.mul_self, one_smul]
@[simp] theorem swap_swap (d) : S.swap (S.swap d) = d := by ext; simp

theorem op_both (c : I → K) (d) : op (mk₃ c) • S.both d = S.both fun q => op (c q) • d q := by
  simp only [both_apply, op_vec, Pi.smul_apply, map_smul, Variety.smul_eq, unop_op, Finset.sum_mul, mul_assoc]

theorem const_comb {c : K} (o : Lies S.Aᶜ c) (q) (x : Fin (S.n q) → K) : ev (emb K F c) * comb K (ev <| S.E q ·) x = comb K (ev <| S.E q ·) (ev c * x ·) := by
  simp only [comb_eq, Finset.mul_sum, map_mul, map_ev, ((commute_off o (S.lies_E q _)).map ev).left_comm]

theorem commute_cut {c : K} (o : Lies S.Aᶜ c) (q v) : Commute (S.cut q v) (ev c) :=
  ((Apart.commute ⟨_, S.lies_V q v, o⟩).map ev).mul_left (evenEmbedding_apart_oddEmbedding c _).commute.symm

theorem off {X : Type} [MulAction 𝔖 X] {x : X} (h : Lies S.B x) : Lies S.Aᶜ x := h.mono S.disjoint.subset_compl_left

theorem isPoly_const {c : I → K} (o : ∀ q, Lies S.Aᶜ (c q)) : S.IsPoly 0 (emb _ _ (mk₃ c)) := by
  rintro w _ ⟨x, h, rfl⟩
  refine ⟨fun q l => ev (c q) * x q l, fun q l => by rw [zero_add, (S.commute_cut (o q) ..).left_comm, h], ?_⟩
  simp only [emb_mk₃, Pads.out_apply, smul_vec, S.const_comb (o _)]

def lift (δ : ℝ) (c : S.Coeffs) : S.Pairs := fun q j a b => ev (S.V' q (δ, δ) * S.U q j a) * c q b

theorem lies_low (q v j a) : Lies S.B (S.V' q v * S.U q j a) := (lying K _).mul_mem (S.lies_V' ..) (S.lies_U ..)

theorem nested' (q) (l : v ≤ w) : ev (S.V' q w) * ev (S.V' q v) = ev (S.V' q v) := by simp only [← S.smul_cut, ← smul_mul', S.cut_cut q l]

theorem hasPair_lift {c} (h : S.Has v c) (δ) : S.HasPair (δ, δ) v (S.lift δ c) := fun q j a b =>
  ⟨by simp only [lift, map_mul, ← mul_assoc, S.nested' q le_rfl], by rw [lift, (S.commute_cut (S.off (S.lies_low ..)) ..).left_comm, h]⟩

theorem both_lift (p : 0 < δ) (c) : S.both (S.lift δ c) = S.out c := by
  rw [← one_smul (Up F) (S.out c), ← S.one, Pads.out_apply, smul_vec]
  refine vec_congr ((S.low p).mono fun q e => ?_)
  unfold lift
  simp only [e, map_sum, Finset.sum_mul, map_mul, mul_assoc, S.const_comb (S.off (S.lies_U ..))]

variable {S} {d : S.Pairs}

theorem HasPair.mono (h : S.HasPair v w d) (l : v ≤ v') (k : w ≤ w') : S.HasPair v' w' d := fun q j a b =>
  ⟨by rw [← (h q j a b).1, ← mul_assoc, S.nested' q l], by rw [← (h q j a b).2, ← mul_assoc, S.cut_cut q k]⟩

theorem HasPair.swap (h : S.HasPair v w d) : S.HasPair w v (S.swap d) := fun q j a b =>
  ⟨by rw [swap_apply, ← S.smul_cut, ← smul_mul', (h ..).2], by rw [swap_apply, ← S.smul_smul (S.cut q v), S.smul_cut, ← smul_mul', (h ..).1]⟩

variable (S) in
def Swapped (x y : AmbientSpace K F) : Prop := ∃ v w d, S.HasPair v w d ∧ S.both d = x ∧ S.both (S.swap d) = y

namespace Swapped
variable {x y x' y' : AmbientSpace K F}

theorem symm : S.Swapped x y → S.Swapped y x | ⟨_, _, _, h, a, b⟩ => ⟨_, _, _, h.swap, b, by simpa using a⟩

theorem add : S.Swapped x y → S.Swapped x' y' → S.Swapped (x + x') (y + y') := by
  rintro ⟨v, w, d, h, rfl, rfl⟩ ⟨v', w', e, k, rfl, rfl⟩
  refine ⟨v ⊔ v', w ⊔ w', d + e, fun q j a b => ?_, by simp, by simp⟩
  simp [mul_add, h.mono (le_sup_left (b := v')) (le_sup_left (b := w')) q j a b, k.mono (le_sup_right (a := v)) (le_sup_right (a := w)) q j a b]

theorem smul (c : Up K) : S.Swapped x y → S.Swapped (op c • x) (op (S.γ • c) • y) := by
  rintro ⟨v, w, d, h, rfl, rfl⟩
  obtain ⟨c, rfl⟩ := mk₃_surjective c
  refine ⟨v, w, _, fun q j a b => by simp [← mul_assoc, h q j a b], (S.op_both c d).symm, ?_⟩
  rw [smul_mk₃, op_both]; congr 1; ext; simp

theorem const {c : I → K} (o : ∀ q, Lies (S.A ∪ S.B)ᶜ (c q)) : S.Swapped x y → S.Swapped (emb _ (Up F) (mk₃ c) • x) (emb _ (Up F) (mk₃ c) • y) := by
  rintro ⟨v, w, d, h, rfl, rfl⟩
  have a (q) : Lies S.Aᶜ (c q) := (o q).mono (by simp)
  have e (d) : emb _ (Up F) (mk₃ c) • S.both d = S.both fun q j a b => ev (c q) * d q j a b := by
    simp only [emb_mk₃, both_apply, smul_vec, Finset.mul_sum, ← S.const_comb (a _), ((commute_off ((o _).mono (by simp)) (S.lies_E' ..)).map ev).left_comm]
  have fix (q) : S.γ • ev (c q) = ev (c q) := (lies_move _ (o q)).fixed (Set.forall_mem_image.2 S.fix)
  refine ⟨v, w, _, fun q j i b => ⟨?_, by rw [(S.commute_cut (a q) ..).left_comm, (h ..).2]⟩, (e d).symm, by rw [e]; congr 1; ext; simp [fix]⟩
  rw [((Apart.commute ⟨_, S.lies_V' q v, (o q).mono (by simp)⟩).map ev).left_comm, (h ..).1]

end Swapped
end Twin

variable (K F) in
structure Exchange extends Twin K F where
  both_mem {v w d} : toTwin.HasPair v w d → toTwin.both d ∈ toTwin.upTo (v + w)
  symmetric {v w d} : toTwin.HasPair v w d → toTwin.both d = 0 → toTwin.both (toTwin.swap d) = 0

namespace Exchange
variable (S : Exchange K F) {x y : AmbientSpace K F}

def Θ (x : AmbientSpace K F) : AmbientSpace K F := Classical.epsilon (S.Swapped x)

variable {S}

theorem Θ_eq (h : S.Swapped x y) : S.Θ x = y := by
  obtain ⟨v, w, d, k, a, b⟩ := (show S.Swapped x (S.Θ x) from Classical.epsilon_spec ⟨y, h⟩).add (h.smul (-1))
  simp only [smul_neg, smul_one, op_neg, op_one, neg_smul, one_smul, add_neg_cancel] at a b
  exact add_neg_eq_zero.1 (b.symm.trans (S.symmetric k a))

theorem Θ_spec (m : x ∈ S.O v) : S.Swapped x (S.Θ x) ∧ S.Θ x ∈ S.O v := by
  obtain ⟨δ, p, c, h, rfl⟩ := S.mem_O.1 m
  have k := S.hasPair_lift h (δ / 2)
  have s : S.Swapped _ _ := ⟨_, _, _, k, S.both_lift (half_pos p) c, rfl⟩
  exact Θ_eq s ▸ ⟨s, S.mem_O.2 ⟨_, half_pos p, S.upTo_mono (by constructor <;> dsimp <;> linarith) (S.both_mem k.swap)⟩⟩

theorem Θ_mem (m : x ∈ S.O v) : S.Θ x ∈ S.O v := (Θ_spec m).2
theorem Θ_Θ (m : x ∈ S.O v) : S.Θ (S.Θ x) = x := Θ_eq (Θ_spec m).1.symm
theorem Θ_add (m : x ∈ S.O v) (k : y ∈ S.O w) : S.Θ (x + y) = S.Θ x + S.Θ y := Θ_eq ((Θ_spec m).1.add (Θ_spec k).1)
theorem Θ_smul (m : x ∈ S.O v) (c : Up K) : S.Θ (op c • x) = op (S.γ • c) • S.Θ x := Θ_eq ((Θ_spec m).1.smul c)

variable (S) in
theorem exists_matrix [Serves K F] (X : ∀ q, Matrix (α × Fin (S.n q)) (α × Fin (S.n q)) K) (o : ∀ q a b, Lies (TestsBoundedBy.even '' S.B)ᶜ (X q a b))
    (deg : ∀ q a b, S.cut q v * X q a b = X q a b) : ∃ z : Matrix α α (Up F), (∀ a b, S.IsPoly v (z a b) ∧ Lies S.Aᶜ (z a b)) ∧
      (∀ c : α → S.Coeffs, (∀ q, (fun p => c p.1 q p.2) ∈ Mx.img (X q)) → ∃ t : α → AmbientSpace K F, ∀ a, ∑ b, z a b • t b = S.Θ (S.out (c a))) ∧
      ∀ {w x} b, x ∈ S.upTo w → ∃ d : α → S.Pairs, (∀ q j l, (fun p => d p.1 q j l p.2) ∈ Mx.img (X q)) ∧ ∀ a, S.HasPair w v (d a) ∧ S.Θ (z a b • x) = S.both (d a) := by
  choose Z off e using fun q a b => S.moves (o q a b)
  have fix (q a b) : ev (S.V' q v) * ev (Z q a b) = ev (Z q a b) := by rw [← e, ← S.smul_cut, ← smul_mul', deg]
  let M (q) : Matrix α (Fin (S.m q) × α × Fin (S.n q)) F := .of fun a p => ∑ l, S.E' q p.1 l * emb K F (Z q (a, l) p.2)
  have : ∀ q, ∃ (w : Matrix (Fin (S.m q) × α × Fin (S.n q)) α K) (t : Matrix α (Fin (S.m q) × α × Fin (S.n q)) F),
      (∀ p b, Lies S.Aᶜ (w p b)) ∧ M q * w.map (emb K F) * t = M q := fun q => by
    obtain ⟨w, t, k⟩ := exists_sample K (M q)
    have l : Lies S.Aᶜ fun a p => M q a p := lies_pi.2 fun a => lies_pi.2 fun p => (lying F S.Aᶜ).sum_mem (t := .univ) fun l _ =>
      (lying F S.Aᶜ).mul_mem (S.off (S.lies_E' q p.1 l)) ((emb K F).lies_iff.2 (off q (a, l) p.2))
    obtain ⟨g, same, l⟩ := l.exists_copy S.countable (Nominal.lies fun p b => w p b)
    replace same (a p) : g • M q a p = M q a p := congrFun₂ same a p
    refine ⟨.of (g • w · ·), .of (g • t · ·), fun p b => (l.apply p).apply b, Matrix.ext fun a p => ?_⟩
    simpa only [mul_apply, Finset.smul_sum, smul_mul', same, map_apply, of_apply, show ∀ c, g • emb K F c = emb K F (g • c) from fun c => ((emb K F).map_smul' g c).symm] using
      congrArg (g • · a p) k
  choose w t away k using this
  let C (q j l a b) := ∑ p, Z q (a, l) p * w q (j, p) b
  have free (q j l a b) : Lies S.Aᶜ (C q j l a b) := (lying K _).sum_mem fun _ _ => mul_mem (off ..) (away ..)
  have val (q a b) : (M q * (w q).map (emb K F)) a b = ∑ j, ∑ l, S.E' q j l * emb K F (C q j l a b) := by
    rw [mul_apply, Fintype.sum_prod_type]
    simp only [M, C, of_apply, map_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have key (a b) {u c} (h : S.Has u c) : letI d : S.Pairs := fun q j l i => ev (C q j l a b) * c q i
      S.HasPair v u d ∧ S.both d = limitMatrix (fun q => M q * (w q).map (emb K F)) a b • S.out c := by
    refine ⟨fun q j l i => ⟨?_, by rw [(S.commute_cut (free ..) ..).left_comm, h]⟩, ?_⟩
    · simp only [C, map_sum, map_mul, ← mul_assoc, Finset.mul_sum, fix]
    · simp only [limitMatrix, of_apply, val, Pads.out_apply, smul_vec, Twin.both_apply, map_sum, Finset.sum_mul, map_mul, mul_assoc, S.const_comb (free ..)]
  refine ⟨limitMatrix fun q => M q * (w q).map (emb K F), fun a b => ⟨?_, ?_⟩, fun c m => ?_, ?_⟩
  · rintro u _ ⟨c, h, rfl⟩; exact (key a b h).2 ▸ S.both_mem (key a b h).1
  · refine UltraPower.lies_mk _ fun _ => UltraPower.lies_mk _ fun _ => UltraPower.lies_mk _ fun _ => (congrArg (Lies S.Aᶜ) (val ..)).mpr ?_
    exact (lying F _).sum_mem fun _ _ => sum_mem fun _ _ => mul_mem (S.off (S.lies_E' ..)) ((emb K F).lies_iff.2 (free ..))
  · choose y m using m
    replace m (q a l) : c a q l = ∑ p, X q (a, l) p * y q p := (congrFun (m q) (a, l)).symm
    have has (a) : S.Has v (c a) := fun q l => by simp only [m, Finset.mul_sum, ← mul_assoc, deg]
    let s (q) (p : Fin (S.m q) × α × Fin (S.n q)) := comb K (ev <| S.E q ·) fun l => S.γ • (ev (S.V' q (1, 1) * S.U q p.1 l) * y q p.2)
    refine ⟨fun b => vec K fun q => ((t q).map ev *ᵥ s q) b, fun a => .trans ?_ (Θ_eq ⟨_, _, _, S.hasPair_lift (has a) 1, S.both_lift one_pos _, rfl⟩).symm⟩
    simp only [limitMatrix, of_apply, smul_vec, ← map_sum, Finset.sum_fn]
    refine congrArg (vec K) (funext fun q => ?_)
    change ((M q * (w q).map (emb K F)).map ev *ᵥ _) a = _
    rw [mulVec_mulVec, ← Matrix.map_mul, k, mulVec, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [M, map_apply, of_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun l _ => ?_)
    simp only [map_mul ev (S.E' ..), mul_assoc, s, S.const_comb (off ..), ← Finset.mul_sum, ← map_sum]
    refine congrArg _ (congrArg _ (funext fun i => ?_))
    have c (p) : Commute (ev (S.V' q (1, 1) * S.U q j i)) (X q (a, l) p) := Apart.commute ⟨_, lies_move _ (S.lies_low ..), o ..⟩
    simp only [Finset.sum_apply, Twin.swap_apply, Twin.lift, m, Finset.mul_sum, (c _).left_comm, Finset.smul_sum, smul_mul' S.γ (X ..), e]
  · rintro u _ b ⟨c, h, rfl⟩
    refine ⟨_, fun q j l => ⟨fun p => S.γ • (ev (w q (j, p) b) * c q l), funext fun p => ?_⟩, fun a => ⟨(key a b h).1.swap, Θ_eq ⟨_, _, _, (key a b h).1, (key a b h).2, rfl⟩⟩⟩
    simp [C, mulVec, dotProduct, Finset.sum_mul, Finset.smul_sum, ← e, mul_assoc]

end FormsAsCovers.Summit.Prime.Yoneda.Exchange
