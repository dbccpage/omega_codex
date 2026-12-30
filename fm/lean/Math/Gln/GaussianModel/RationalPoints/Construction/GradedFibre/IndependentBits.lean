import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.FlagCovariance
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.OrbitCentres
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub GaussianFoundations.Flag Maass Function
variable {L : Lin} [World L] {P T I Λ : Type} [Fintype P] [Fintype T] [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] (Q : Partition L P) {η : ℝ}

theorem rk_mix_eq_sum (X : P → L.Sub Unit) : rk (Q.mix X) = ∑ a, rk (X a ⊓ Q a) := by
  rw [Q.mix_unit]
  induction (univ : Finset P) using Finset.cons_induction with
  | empty => simp
  | cons a s n h =>
    rw [sup_cons, sum_cons, ← h, ← rk_sup_add_inf,
      ((Q.disjoint_sup (disjoint_singleton_left.2 n)).mono (a := X a ⊓ Q a) (by simp) (sup_mono_fun fun _ _ => inf_le_right)).eq_bot]; simp

theorem le_map_event (g : P → T) (a) : Q a ≤ Q.map g (g a) := by classical rw [Q.map_apply]; exact le_sup (by simp)

theorem sign_unit (s : P → ZMod 2) {a x} (h : x ∈ Q a) : sign Q s x = if s a = 0 then x else -x := sign_apply Q s (by rwa [pow_unit])

variable {Q} in
theorem signs_eq {Q' : Partition L T} {s s'} (h : ∀ a, ∃ b, Q a ≤ Q' b ∧ s a = s' b) : signs Unit Q s = signs Unit Q' s' :=
  DFunLike.ext _ _ fun X => congrArg (Lin.Map.image · X) <| map_ext Q fun a x m => by
    obtain ⟨b, l, e⟩ := h a
    rw [pow_unit] at m; rw [sign_unit Q s m, sign_unit Q' s' (l m), e]

def bit {Z E : L.Sub Unit} (c : IsCompl Z E) : Partition L (ZMod 2) :=
  have e : (univ : Finset (ZMod 2)) = {1, 0} := by decide
  ⟨fun a => if a = 0 then E else Z, by simp [e, c.sup_eq_top], by simp [e, rk_add_of_isCompl c]⟩

theorem bit_apply {Z E : L.Sub Unit} (c : IsCompl Z E) (a) : bit c a = if a = 0 then E else Z := rfl

theorem bit_in {Z E : L.Sub Unit} (c : IsCompl Z E) {C : Class L} (z : C Z) (e : C E) : (bit c).In C := fun a => by rw [bit_apply]; split <;> assumption

theorem sign_bit {Z E : L.Sub Unit} (c : IsCompl Z E) : sign (bit c) id = 1 - (projAlong c + projAlong c) := map_ext (bit c) fun a x m => by
  rw [sign_apply _ _ m]; rw [pow_unit, bit_apply] at m
  split at m
  · simp [(projAlong_eq_zero c).2 m, *]
  · simp [(projAlong_eq_self c).2 m, *]

theorem hasMap_op {C : Class L} (h : Q.In C) {ι κ : Type} [Finite ι] [Finite κ] {T : P → L.Map ι κ} (t : ∀ a, C.HasMap (T a)) : C.HasMap (op Q T) :=
  .sum fun a _ => (t a).comp (hasMap_proj Q h a)

theorem hasMap_sign {C : Class L} (h : Q.In C) (s) : C.HasMap (sign (ι := Unit) Q s) := hasMap_op Q h fun a => by split; exacts [.one, .neg .one]

variable (I) in
structure Bits where
  bit : P → I → Partition L (ZMod 2)
  indep (a) : Pairwise fun i j => ∀ c d, Indep (bit a i c) (bit a j d)
  off (a i) : (bit a i).In Q.Off

namespace Bits
variable {Q} (E : Bits I Q)

def cell (a : P) (r : I → ZMod 2) : L.Sub Unit := univ.inf fun i => E.bit a i (r i)

theorem sup_cell (a) : univ.sup (E.cell a) = ⊤ := by
  unfold cell
  induction (univ : Finset I) using Finset.induction with
  | empty => exact sup_const univ_nonempty _
  | insert i s n h =>
    refine top_unique (h ▸ Finset.sup_le fun r _ => ?_)
    rw [← (E.bit a i).mix_const (Z := s.inf _) fun c => .finsetInf fun j m => E.indep a (ne_of_mem_of_not_mem m n) _ c]
    refine (Partition.mix_le_iff' _).2 fun c => le_sup_of_le (mem_univ (update r i c)) ?_
    rw [inf_insert, update_self, pow_unit, inf_comm]
    exact inf_le_inf_left _ (inf_mono_fun fun j m => by rw [update_of_ne (ne_of_mem_of_not_mem m n)])

@[simps] def joint : Partition L (P × (I → ZMod 2)) :=
  have o (a r) : Indep (E.cell a r) (Q a) := .finsetInf fun i _ => E.off a i _ a
  ⟨fun p => E.cell p.1 p.2 ⊓ Q p.1, by
    rw [← univ_product_univ, sup_product_left, ← Q.sup_eq]
    exact sup_congr rfl fun a _ => by simpa [sup_cell] using (isProduct_inf.finsetSup fun r (_ : r ∈ univ) => o a r).symm, by
    have this (a : P) : ∑ r, rk (E.cell a r) = 1 := by
      rw [sum_congr rfl fun r _ => show rk (E.cell a r) = _ from rk_finsetInf_indep fun i _ j _ n => E.indep a n (r i) (r j),
        ← Fintype.prod_sum fun i c => rk (E.bit a i c)]
      simp [Partition.sum_rk]
    simp [Fintype.sum_prod_type, (o _ _).rk_inf, ← sum_mul, this, Q.sum_rk]⟩

theorem joint_le (p i) : E.joint p ≤ E.bit p.1 i (p.2 i) := inf_le_of_left_le (inf_le (mem_univ i))

theorem sign_snd (i) : sign (ι := Unit) E.joint (·.2 i) = op Q fun a => sign (E.bit a i) id := map_ext E.joint fun p x m => by
  rw [sign_apply _ _ m, op_apply Q _ (pow_mono inf_le_right m), sign_apply _ _ (pow_mono (E.joint_le p i) m)]; rfl

theorem moves_fst (s : P → ZMod 2) (F) : (signs Unit E.joint).moves (s ·.1) F = (signs Unit Q).moves s F := by
  rw [Action.moves, signs_eq (Q := E.joint) (s := (s ·.1)) (Q' := Q) (s' := s) fun p => ⟨p.1, inf_le_right, rfl⟩]; rfl

end Bits

def dots (g : P → I → ZMod 2) : (I → ZMod 2) →+ P → ZMod 2 := .mk' (fun a p => ∑ i, a i * g p i) fun _ _ => by ext; simp [add_mul, sum_add_distrib]

omit [Fintype P] [DecidableEq I] in
theorem dots_apply (g : P → I → ZMod 2) (a p) : dots g a p = ∑ i, a i * g p i := rfl

omit [Fintype P] in
@[simp] theorem dots_single (g : P → I → ZMod 2) (i) : dots g (Pi.single i 1) = (g · i) := by ext; simp [dots_apply, Pi.single_apply]

theorem exists_fixed (g : P → Λ × I → ZMod 2) {F} (pos : 0 ≤ η) (h : ∀ ℓ a, (signs Unit Q).moves (dots (fun p i => g p (ℓ, i)) a) F ≤ η) :
    ∃ G : Flag (L.Sub Unit), (∀ u v, signs Unit Q (g · v) (G u) = G u) ∧ d2 G F ≤ √(Fintype.card Λ) * η := by
  refine (((signs Unit Q).comp (dots g)).exists_centre_le F bits_add_self fun a => ?_).imp fun G =>
    .imp_left fun f u v => by simpa using congr($(f (Pi.single v 1)) u)
  rw [Action.moves_comp, show dots g a = ∑ ℓ, dots (fun p i => g p (ℓ, i)) fun i => a (ℓ, i) by ext; simp [dots_apply, Fintype.sum_prod_type]]
  refine le_of_sq_le_sq ((Action.moves_sum _ _ bits_add_self ..).trans ?_) (by positivity)
  exact (sum_le_sum fun ℓ _ => pow_le_pow_left₀ (by simp) (h ℓ _) 2).trans (by simp [mul_pow])

variable [Halves L]

omit [DecidableEq I] in
theorem mix_of_signs {g : P → I → ZMod 2} {X : L.Sub Unit} (h : ∀ i, signs Unit Q (g · i) X = X) (ρ : P → T) (e : ∀ a b, g a = g b → ρ a = ρ b) :
    ((Q.map ρ).mix fun _ => X) = X := ((Partition.mix_le_iff' _).2 fun _ => inf_le_left).antisymm <| le_trans (splits_of_signs Q g h) <|
  Finset.sup_le fun a _ => le_trans (inf_le_inf_left _ <| Finset.sup_le fun b m => e b a (by simpa using m) ▸ pow_mono (le_map_event Q ρ b))
    ((Q.map ρ).inf_le_mix (fun _ => X) (ρ a))

theorem moves_twist {g : P → I → ZMod 2} {G : Flag (L.Sub Unit)} (f : ∀ u i, signs Unit Q (g · i) (G u) = G u)
    (φ : (I → ZMod 2) →+ P → ZMod 2) (h : ∀ b, (signs Unit Q).moves (φ b) G ≤ η) : (signs Unit Q).moves (fun p => φ (g p) p) G ≤ 2 * η := by
  let m (c b : I → ZMod 2) := d2 ((G.map (signs Unit Q (φ b))).map (induce ⊥ (Q.map g c))) (G.map (induce ⊥ (Q.map g c))) ^ 2
  have e (b : (I → ZMod 2) → I → ZMod 2) : (signs Unit Q).moves (fun p => φ (b (g p)) p) G ^ 2 = ∑ c, 1 * m c (b c) := by
    refine d2_of_ranks (by simp) fun s t => ?_
    rw [← mix_of_signs Q (X := _ ⊓ G t) (fun i => by
      rw [(Action.isEmb ..).inf, f, map_apply, ← Action.add, add_comm, Action.add, f]) g fun _ _ => id, rk_mix_eq_sum]
    refine sum_congr rfl fun c _ => ?_
    have l : Q.map g c ≤ (sign Q (fun p => φ (b (g p)) p) - sign Q (φ (b c)) : L.Map Unit Unit).ker :=
      Q.map_apply g c ▸ Finset.sup_le fun a e x m => by simp [sign_unit Q _ m, (mem_filter.1 e).2]
    simp only [map_apply, ← induce_bot_inf, rk_induce bot_le, inf_bot_eq, rk_bot, sub_zero, one_mul]
    congr 1; ext x
    exact and_congr_left fun k => and_congr_left fun _ => (mem_signs Q).trans <| .trans (by rw [sub_eq_zero.1 (Lin.Map.mem_preimage.1 (l k))]) (mem_signs Q).symm
  have k : ∑ b, (signs Unit Q).moves (fun p => φ (g p + b) p) G ^ 2 = ∑ b, (signs Unit Q).moves (φ b) G ^ 2 := by
    rw [sum_congr rfl fun b _ => e (· + b), sum_congr rfl fun b _ => e fun _ => b, sum_comm, eq_comm, sum_comm]
    exact sum_congr rfl fun c _ => (Equiv.sum_comp (.addLeft c) _).symm
  have l (b) := (signs Unit Q).moves_add (fun p => φ (g p + b) p) (φ b) G (bits_add_self _)
  simp only [show ∀ b, (fun p => φ (g p + b) p) + φ b = fun p => φ (g p) p by simp [funext_iff, add_assoc, CharTwo.add_self_eq_zero]] at l
  have l := sum_le_sum fun b (_ : b ∈ univ) => l b
  have u := sum_le_sum fun b (_ : b ∈ univ) => pow_le_pow_left₀ (by simp) (h b) 2
  simp only [sum_add_distrib, k, sum_const, nsmul_eq_mul] at l u
  have pos : (0 : ℝ) < #(univ : Finset (I → ZMod 2)) := by simp
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (by nlinarith [sq_nonneg η]) pos) (by simpa using h 0)

omit [Halves L] in
theorem _root_.GaussianFoundations.Points.HardFlag.proj_eq {C : ℝ} {n : ℕ} (h : HardFlag L C n) {ι : Type} [Finite ι] (π) (x : ι → L.M) :
    Recording.proj h.partition π x = fun i => h.proj π (x i) := by
  conv_lhs => rw [show x = ∑ π, fun i => h.proj π (x i) by ext; simp [h.sum_proj]]
  simp [fun σ => proj_apply h.partition (a := π) (mem_pow.2 fun i => h.proj_mem σ (x i))]

omit [Halves L] in
theorem _root_.GaussianFoundations.Points.HardFlag.moves_sq {C : ℝ} {n : ℕ} (h : HardFlag L C n) (a b) :
    (signs Unit h.partition).moves (Recording.bits a b) h.F ^ 2 ≤ 8 * C ^ 2 / n := by
  let ι := Fin h.R → Bool
  obtain ⟨e⟩ : Nonempty (Bool ≃ ZMod 2) := ⟨finTwoEquiv.symm⟩
  let auto (T : L.Map ι ι) (i : Injective T) : Flag.Map (L.Sub ι) (L.Sub ι) :=
    .ofRk T.image (fun _ _ => T.image_mono) (eq_of_le_of_rk_le le_top (T.rk_image_eq _ i).ge) (T.rk_image_eq · i)
  let U : L.Map ι ι := op h.partition fun π => .ofMat (.pull (· ∘ π))
  have hU (x) : U x = fun b => ∑ π, h.proj π (x (b ∘ π)) := by ext; simp [U, op, h.proj_eq]
  have iU : Injective U := injective_op (by simp) fun π x y k => funext fun b => by simpa [comp_assoc] using congrFun k (b ∘ π.symm)
  let V : L.Map ι ι := (Lin.Map.ofMat (.pull (·, ()))).comp (.tuple fun b : ι => (sign h.partition (Recording.bits a (e ∘ b))).comp (.ofMat (.pull fun _ => b)))
  have hV (x b) : V x b = sign h.partition (Recording.bits a (e ∘ b)) (fun _ => x b) () := by simp [V]
  have iV : Involutive V := fun x => funext fun b => by simp only [hV]; exact congrFun (sign_sign _ _ fun _ => x b) ()
  let A := h.F.map (powMap ι)
  let B := A.map (auto U iU)
  have d := h.bits A B (fun _ => rfl) fun u x => hU x ▸ (Lin.Map.mem_image.trans iU.mem_set_image).symm
  have s : (auto V iV.injective).IsSpec := ⟨(V.rk_image_eq · iV.injective)⟩
  have f : B.map (auto V iV.injective) = B := Flag.ext fun u => eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 <| Lin.Map.image_le_iff.2 fun x m => by
    refine Lin.Map.mem_preimage.2 <| Lin.Map.mem_preimage.2 <| Lin.Map.mem_image.2 ⟨fun b => if ∑ i, a i * e (b i) = 0 then x b else -x b, mem_pow.2 fun b => ?_, ?_⟩
    · split; exacts [mem_pow.1 m b, neg_mem (mem_pow.1 m b)]
    ext b
    rw [hV, hU, hU, ← sum_fn univ fun π (_ : Unit) => h.proj π (x (b ∘ π)), map_sum, Finset.sum_apply]
    refine sum_congr rfl fun π _ => ?_
    rw [sign_unit h.partition _ (h.proj_mem π _), bits_apply]; simp only [comp_apply]; split <;> simp) (s.rk_eq _).ge
  have t : d2 (A.map (auto V iV.injective)) A ≤ 2 * (C / √n * √(2 ^ h.R)) := by
    have := s.d2_le A B
    rw [f] at this; rw [div_le_iff₀ (by positivity)] at d
    linarith [d2_triangle (A.map (auto V iV.injective)) B A, d2_comm A B]
  have k : d2 (A.map (auto V iV.injective)) A ^ 2 = ∑ b : ι, 1 * (signs Unit h.partition).moves (Recording.bits a (e ∘ b)) h.F ^ 2 := by
    refine d2_of_ranks (by simp) fun s t => ?_
    simp only [one_mul]; rw [← rk_pi, ← rk_reindex (.prodPUnit ι)]; congr 1; ext x
    have : x ∈ A.map (auto V iV.injective) s ↔ V x ∈ A s := Lin.Map.mem_image.trans (by simp [iV.eq_iff])
    rw [Lin.Sub.mem_inf, this]; simp [A, mem_signs, forall_and, hV]
  have m := ((signs Unit h.partition).comp (Recording.bits a)).moves_le_mean b h.F bits_add_self
  rw [← Equiv.sum_comp (.piCongrRight fun _ => e)] at m
  have t := pow_le_pow_left₀ (by simp) t 2
  simp only [k, one_mul] at t
  refine le_of_mul_le_mul_left (m.trans ((mul_le_mul_of_nonneg_left t zero_le_two).trans_eq ?_)) (by simp)
  simp [mul_pow, div_pow]; ring

end GaussianFoundations.Points.Construction.Recording
