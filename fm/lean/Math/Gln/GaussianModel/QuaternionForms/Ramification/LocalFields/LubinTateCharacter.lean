import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.LubinTateLemma
import Gln.GaussianModel.QuaternionForms.Ramification.LocalFields.KummerArtinSchreier

noncomputable section
namespace QuaternionForms.Local.Fields
open Polynomial MulAction
variable {p : ℕ} [hp : Fact p.Prime] {a c x y π π' : PadicAlgCl p} {v w θ τ : WeilGroup p} {J : Subgroup (WeilGroup p)} {f m n : ℕ}
  {s t : PadicAlgCl p → PadicAlgCl p}

def Prim (f : ℕ) (π : 𝕂) (n : ℕ) (x : 𝕂) : Prop := (lub f π)^[n] x ^ (p ^ f - 1) + π = 0

theorem tors_succ : Tors f π (n + 1) x ↔ Tors f π n x ∨ Prim f π n x := by rw [Tors, Function.iterate_succ_apply', lub_eq, mul_eq_zero]; rfl
theorem Prim.tors (h : Prim f π n x) : Tors f π (n + 1) x := tors_succ.2 (.inr h)

def ground (J : Subgroup 𝕎) (θ : 𝕎) : IntermediateField ℚ_[p] 𝕂 := fixed J ⊓ fixed (.zpowers θ)

theorem mem_ground : a ∈ ground J θ ↔ a ∈ fixed J ∧ θ • a = a := and_congr_right' (mem_fixed.trans (Subgroup.zpowers_le (H := stabilizer 𝕎 a)))

structure Endo (J : Subgroup 𝕎) (f : ℕ) (π : 𝕂) (m : ℕ) (t : 𝕂 → 𝕂) (a : 𝕂) : Prop where
  mult : Mult f π m t a
  tors : ∀ x, Tors f π m x → Tors f π m (t x)
  lub : ∀ x, Tors f π m x → t (lub f π x) = lub f π (t x)
  smul : ∀ x, Tors f π m x → ∀ w ∈ J, t (w • x) = w • t x

namespace Base
variable (b : Base J θ f π)
include b

theorem not_tors (h : Prim f π n x) : ¬Tors f π n x := fun (k : _ = _) => by simp [Prim, k, b.pred_ne, b.ne] at h

theorem lub_surjective : Function.Surjective (lub f π) := by
  obtain ⟨P, d, e, -⟩ := b.exists_iterate 1
  simpa [e] using IsAlgClosed.eval_surjective (p := P) (by simp [d.natDegree_eq, hp.1.ne_zero])

theorem exists_prim (n) : ∃ x, Prim f π n x := by
  obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq (-π) (Nat.pos_of_ne_zero b.pred_ne)
  obtain ⟨x, rfl⟩ := b.lub_surjective.iterate n y
  exact ⟨x, by simp [Prim, e]⟩

theorem norm_prim (h : Prim f π n x) : ‖x‖ ^ ((p ^ f) ^ n * (p ^ f - 1)) = ‖π‖ := by
  induction n generalizing x with
  | zero => simpa using congrArg norm (eq_neg_of_add_eq_zero_left h)
  | succ n ih =>
    have e := ih (x := lub f π x) h
    rw [← e, pow_succ', mul_assoc, pow_mul, ← norm_pow, norm_eq_of_near (y := lub f π x)]
    refine lt_of_lt_of_le ?_ (e ▸ pow_le_of_le_one (norm_nonneg _) (b.tors_lt h.tors.lub).le (by simp [b.pred_ne, hp.1.ne_zero]) : ‖π‖ ≤ _)
    simpa [lub] using mul_lt_of_lt_one_right b.pos (b.tors_lt h.tors)

theorem eisenstein (h : Prim f π n x) : Uniformiser (fixed (stabilizer 𝕎 x ⊓ J)) x ∧ (stabilizer 𝕎 x ⊓ J).relIndex J = (p ^ f) ^ n * (p ^ f - 1) ∧
    ∀ y, Prim f π n y → ∃ w ∈ J, w • x = y := by
  obtain ⟨P, d, e, -⟩ := b.exists_iterate n
  have k (y) : (P ^ (p ^ f - 1) + C π).eval y = 0 ↔ Prim f π n y := by simp [Prim, e]
  simpa only [k] using b.inertial.eisenstein b.toUniformiser (x := x) ((d.pow (p ^ f - 1)).add_right (q := C π)
    (by rw [natDegree_C]; exact Nat.pos_of_ne_zero (by simp [b.pred_ne, hp.1.ne_zero])))
    (fun w m => by simpa [e, smul_iterate, b.fixes m] using congrArg (w • ·) h) (mem_fixed.2 fun _ m => m.1) (b.norm_prim h)

theorem tors_induction {P : 𝕂 → Prop} (top : ∀ x, Prim f π n x → P x) (down : ∀ x, Tors f π (n + 1) x → P x → P (lub f π x))
    (h : Tors f π (n + 1) x) : P x := by
  induction n generalizing x <;> refine (tors_succ.1 h).elim (fun k => ?_) (top x)
  case zero => obtain ⟨y, r⟩ := b.exists_prim 0; exact (show lub f π y = x from Eq.trans r.tors k.symm) ▸ down y r.tors (top y r)
  case succ n ih => exact ih (b.lub_surjective.forall.2 fun y r => down y (Prim.tors r) (top y r)) (fun y r => down y (r.mono (by omega))) k

theorem endo_ext (h : Endo J f π (n + 1) t a) (k : Endo J f π (n + 1) s c) (r : Prim f π n x) (e : t x = s x) (y) : Tors f π (n + 1) y → t y = s y := by
  refine b.tors_induction (P := fun y => t y = s y) (fun y i => ?_) fun y i e => by rw [h.lub y i, k.lub y i, e]
  obtain ⟨w, m, rfl⟩ := (b.eisenstein r).2.2 y i
  rw [h.smul x r.tors w m, k.smul x r.tors w m, e]

theorem endo_comp (h : Endo J f π m t a) (k : Endo J f π m s c) : Endo J f π m (fun x => t (s x)) (a * c) :=
  ⟨h.mult.comp b k.mult rfl k.tors, fun x r => h.tors _ (k.tors x r), fun x r => by rw [k.lub x r, h.lub _ (k.tors x r)],
    fun x r w m => by rw [k.smul x r w m, h.smul _ (k.tors x r) w m]⟩

theorem exists_endo (mem : a ∈ ground J θ) (l : ‖a‖ ≤ 1) (m) : ∃ t, Endo J f π m t a := by
  have fix (c) (m : c ∈ ground J θ) := (mem_ground.1 m).2
  have k := mem_ground.2 ⟨b.mem, b.fix⟩
  obtain ⟨-, t, h, e⟩ := exists_hom b b (F := ground J θ) inf_le_left (fun c m => by rwa [fix c m]) k k (ε := fun _ => a) (fun _ => ⟨mem, l⟩)
    (by simp [Near, b.ne, fix a mem]) m
  exact ⟨t, h, fun x r => (e x r).1, fun x r => by rw [(e x r).2.1, ← (e _ (r.lub.fix b.fix')).2.2 θ fix, smul_inv_smul],
    fun x r w m => (e x r).2.2 w fun c k => mem_fixed.1 k.1 w m⟩

theorem exists_digits (m : ℕ) : ∃ (ι : Type) (g : ι → 𝕂), Nat.card ι = (p ^ f) ^ m ∧ (∀ i, g i ∈ ground J θ ∧ ‖g i‖ ≤ 1) ∧
    ∀ i j, ‖g i - g j‖ ≤ ‖π‖ ^ m → i = j := by
  induction m with
  | zero => exact ⟨Unit, 0, by simp⟩
  | succ m ih =>
    obtain ⟨ι, g, card, int, inj⟩ := ih
    have : NeZero _ := ⟨b.pred_ne⟩
    obtain ⟨z, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot 𝕂 (p ^ f - 1)
    let T := (nthRootsFinset (p ^ f - 1) (1 : 𝕂)).cons 0 fun m => ne_zero_of_mem_nthRootsFinset one_ne_zero m rfl
    have e (t : T) : t.1 ^ p ^ f = t := by
      rw [← pow_sub_one_mul (pow_ne_zero _ hp.1.ne_zero)]
      obtain e | e := Finset.mem_cons.1 t.2
      exacts [by rw [e, mul_zero], by rw [(mem_nthRootsFinset this.pos _).1 e, one_mul]]
    have h (t : T) : Teich t.1 := ⟨f, b.deg_pos, e t⟩
    refine ⟨ι × T, fun i => π * g i.1 + i.2, ?_, fun i => ⟨add_mem (mul_mem (mem_ground.2 ⟨b.mem, b.fix⟩) (int _).1)
      (mem_ground.2 ⟨(h _).mem_fixed b.inertial.le, ((h _).smul b.deg).trans (e _)⟩), add_le (mul_le b.lt.le (int _).2) (h _).le⟩, fun i j l => ?_⟩
    · rw [Nat.card_prod, card, Nat.card_eq_finsetCard, Finset.card_cons, r.card_nthRootsFinset, Nat.sub_add_cancel (one_lt_q b.deg_pos).le, pow_succ]
    have k := (h i.2).eq (h j.2) (by
      convert sub_lt (l.trans_lt (pow_lt_one₀ b.pos.le b.lt m.succ_ne_zero))
        ((mul_le' le_rfl (sub_le (int i.1).2 (int j.1).2)).trans_lt b.lt) using 2; ring)
    exact Prod.ext (inj _ _ (by simpa [k, ← mul_sub, pow_succ', b.pos] using l)) (Subtype.ext k)

theorem exists_coordinate (r : Prim f π n x) : (∀ y, Tors f π (n + 1) y → ∃ a ∈ ground J θ, ∃ t, Endo J f π (n + 1) t a ∧ t x = y) ∧
    ∀ s t a, Endo J f π (n + 1) s a → Endo J f π (n + 1) t a → s x = t x := by
  obtain ⟨ι, g, card, int, inj⟩ := b.exists_digits (n + 1)
  obtain ⟨S, mem, card', -⟩ := b.exists_tors (n + 1)
  choose T h using fun i => b.exists_endo (int i).1 (int i).2 (n + 1)
  have key {t a i} (k : Endo J f π (n + 1) t a) (e : T i x = t x) := (h i).mult.unique b (k.mult.congr (b.endo_ext (h i) k r e))
  have bij := Function.Injective.bijective_of_nat_card_le (f := fun i => (⟨T i x, (mem _).2 ((h i).tors x r.tors)⟩ : S))
    (fun i j e => inj i j (key (h j) (congrArg Subtype.val e))) (by simp [card, card'])
  have onto (y) (k : Tors f π (n + 1) y) : ∃ i, T i x = y := (bij.2 ⟨y, (mem y).2 k⟩).imp fun _ => congrArg Subtype.val
  refine ⟨fun y k => let ⟨i, e⟩ := onto y k; ⟨_, (int i).1, _, h i, e⟩, fun s t a u v => ?_⟩
  obtain ⟨i, e⟩ := onto _ (u.tors x r.tors)
  obtain ⟨j, k⟩ := onto _ (v.tors x r.tors)
  rw [← e, ← k, inj i j (near_le (key u e) (rev_le (key v k)))]

theorem exists_char (m : w ∈ J) (n) : ∃ a ∈ ground J θ, Endo J f π (n + 1) (w • ·) a := by
  obtain ⟨x, r⟩ := b.exists_prim n
  obtain ⟨onto, same⟩ := b.exists_coordinate r
  obtain ⟨a, mem, t, h, e⟩ := onto _ (r.tors.fix (b.fixes m))
  have eq (y) : Tors f π (n + 1) y → w • y = t y := by
    refine b.tors_induction (P := fun y => w • y = t y) (fun y i => ?_) fun y i e => by rw [h.lub y i, smul_lub, b.fixes m, e]
    obtain ⟨c, -, s, k, rfl⟩ := onto y i.tors
    rw [← k.smul x r.tors w m, ← e]; exact same _ _ _ (b.endo_comp k h) (mul_comm a c ▸ b.endo_comp h k)
  exact ⟨a, mem, h.mult.congr eq, fun y i => i.fix (b.fixes m), fun y _ => by rw [smul_lub, b.fixes m],
    fun y i v k => by rw [eq y i, eq _ (i.fix (b.fixes k)), h.smul y i v k]⟩

theorem char_eq (m : w ∈ J) (k : v ∈ J) (r : Prim f π n x) (e : w • x = v • x) : ∀ y, Tors f π (n + 1) y → w • y = v • y :=
  let ⟨_, _, h⟩ := b.exists_char m n; let ⟨_, _, k⟩ := b.exists_char k n; b.endo_ext h k r e

theorem char_injective (m : w ∈ J) (k : v ∈ J) (s : Mult f π (n + 1) (w • ·) a) (t : Mult f π (n + 1) (v • ·) a) :
    ∀ y, Tors f π (n + 1) y → w • y = v • y := by
  obtain ⟨x, r⟩ := b.exists_prim n
  obtain ⟨_, -, i⟩ := b.exists_char m n
  obtain ⟨_, -, j⟩ := b.exists_char k n
  exact b.char_eq m k r ((b.exists_coordinate r).2 _ _ a { i with mult := s } { j with mult := t })

theorem char_surjective (mem : a ∈ ground J θ) (unit : ‖a‖ = 1) (n) : ∃ w ∈ J, Mult f π (n + 1) (w • ·) a := by
  obtain ⟨x, r⟩ := b.exists_prim n
  obtain ⟨t, h⟩ := b.exists_endo mem unit.le (n + 1)
  have comm (k : ℕ) (y) (i : Tors f π (n + 1) y) : Tors f π (n + 1) ((lub f π)^[k] y) ∧ t ((lub f π)^[k] y) = (lub f π)^[k] (t y) := by
    induction k with
    | zero => exact ⟨i, rfl⟩
    | succ k ih => simp only [Function.iterate_succ_apply']; exact ⟨ih.1.lub, by rw [h.lub _ ih.1, ih.2]⟩
  obtain ⟨i, e⟩ := comm n x r.tors
  obtain ⟨w, m, e⟩ := (b.eisenstein r).2.2 _ ((tors_succ.1 (h.tors x r.tors)).resolve_left
    fun k => h.mult.ne_zero b n.succ_ne_zero unit i (b.not_tors r) (e.trans k))
  obtain ⟨_, -, k⟩ := b.exists_char m n
  exact ⟨w, m, h.mult.congr (b.endo_ext k h r e)⟩

theorem char_mul (s : Mult f π m (v • ·) a) (t : Mult f π m (w • ·) c) (k : w ∈ J) : Mult f π m ((v * w) • ·) (a * c) :=
  s.comp b t rfl fun _ r => r.fix (b.fixes k)

theorem exists_lang (mem : a ∈ fixed J) (unit : ‖a‖ = 1) (n : ℕ) : ∃ ε ∈ fixed J, ‖ε‖ = 1 ∧ ‖a * θ • ε - ε‖ < ‖π‖ ^ n := by
  have ne : a ≠ 0 := by rintro rfl; simp at unit
  have lift (y : 𝕂) (l : ‖y‖ ≤ 1) : ∃ t, Teich t ∧ ‖t - y‖ < 1 ∧ ‖a * θ • t - t - (a * y ^ p ^ f - y)‖ < 1 := by
    obtain ⟨t, h, k⟩ := exists_teich l
    refine ⟨t, h, rev_lt k, ?_⟩
    convert sub_lt ((mul_le unit.le (PadicAbsoluteGaloisGroup.norm_pow_sub_le h.le l (p ^ f))).trans_lt (rev_lt k)) (rev_lt k) using 2
    rw [h.smul b.deg]; ring
  induction n with
  | zero =>
    obtain ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ (Nat.pos_of_ne_zero b.pred_ne)
    have u := (pow_eq_one_iff_of_nonneg (norm_nonneg y) b.pred_ne).1 (by simpa [unit] using congrArg norm e)
    obtain ⟨t, h, k, l⟩ := lift y u.le
    exact ⟨t, h.mem_fixed b.inertial.le, (norm_eq_of_near (u ▸ k)).trans u, by simpa [← pow_sub_one_mul (pow_ne_zero f hp.1.ne_zero) y, e, ne] using l⟩
  | succ n ih =>
    obtain ⟨ε, m, u, l⟩ := ih
    have l := b.le_mul (sub_mem (mul_mem mem (smul_mem_fixed b.normal m)) m) (pow_mem b.mem n) (by simpa)
    obtain ⟨y, e⟩ := exists_schreier b.deg_pos a⁻¹ ((ε - a * θ • ε) / π ^ (n + 1) / a)
    obtain ⟨t, h, -, k⟩ := lift y <| not_lt.1 fun big => (one_lt_pow₀ big (pow_ne_zero f hp.1.ne_zero)).not_ge <| by
      rw [← norm_pow, ← norm_eq_of_near (x := y ^ p ^ f - a⁻¹ * y) (by simpa [unit] using lt_self_pow₀ big (one_lt_q b.deg_pos)), e]
      simpa [unit, norm_sub_rev ε, pow_succ'] using div_le_one_of_le₀ l (by positivity)
    refine ⟨ε + π ^ (n + 1) * t, add_mem m (mul_mem (pow_mem b.mem _) (h.mem_fixed b.inertial.le)), (norm_eq_of_near ?_).trans u, ?_⟩
    · rw [add_sub_cancel_left, u]; exact (mul_le' (norm_pow _ _).le h.le).trans_lt (pow_lt_one₀ b.pos.le b.lt n.succ_ne_zero)
    refine lt_of_eq_of_lt ?_ (mul_lt_of_lt_one_right (pow_pos b.pos _) k)
    have := b.ne
    rw [← norm_pow, ← norm_mul, eq_add_of_sub_eq e, smul_add, smul_mul', smul_pow', b.fix]; congr 1; field_simp; ring

theorem char_change (b' : Base J θ f π') (m : w ∈ J) (h : Mult f π' (n + 1) (w • ·) a) : Mult f π (n + 1) (w • ·) a := by
  choose ε mem unit l using b.exists_lang (div_mem b.mem b'.mem) (b.ratio b')
  obtain ⟨i, t, k, e⟩ := exists_hom b b' le_rfl (fun _ => smul_mem_fixed b.normal) b.mem b'.mem (fun n => ⟨mem n, (unit n).le⟩)
    (squeeze_zero_norm (fun n => (l n).le) (tendsto_pow_atTop_nhds_zero_of_lt_one b.pos.le b.lt)) (n + 1)
  obtain ⟨c, -, s⟩ := b.exists_char m n
  have := (k.comp b s.mult rfl s.tors).unique b ((h.comp b' k (b'.norm_eq b.toUniformiser) fun x r => (e x r).1).congr
    fun x r => (e x r).2.2 w fun c k => mem_fixed.1 k w m)
  exact s.mult.near (by rwa [mul_comm a, ← mul_sub, norm_mul, unit, one_mul] at this)

theorem char_conj (t : τ ∈ Subgroup.normalizer (J : Set 𝕎)) (fix : θ • τ • π = τ • π) (m : w ∈ J) (h : Mult f π (n + 1) (w • ·) a) :
    Mult f π (n + 1) ((τ * w * τ⁻¹) • ·) (τ • a) :=
  b.char_change ⟨b.of_norm (smul_mem_fixed t b.mem) (by simp), b.inertial, b.normal, b.deg, b.deg_pos, fix⟩ (conj_mem t m) (h.conj τ)

end Base
end QuaternionForms.Local.Fields
