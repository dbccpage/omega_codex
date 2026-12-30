import Gln.GaussianModel.SteinbergForms.Descent.Kernels.PermutationIsomorphism
import Gln.GaussianModel.SteinbergForms.Descent.Kernels.RankConvexity

noncomputable section
namespace SteinbergForms.Descent
open GaussianFoundations Lin.Sub Kernel

variable {Ω : Lin} {J J' J'' I I' Λ : Type} [Preorder J] [Preorder J'] [Preorder J''] [DecidableEq I] [DecidableEq I']

theorem Kernel.h_eq_of_bijective [Ranked Ω] {A : Cx Ω J} {E : Cx Ω J'} {S S'} (f : Mat A.ι E.ι)
    (c : ∀ {n x}, x ∈ A.sub n S → E.d.app (f.app x) = f.app (A.d.app x)) (m : ∀ n, (A.sub n S).map f = E.sub n S')
    (i : ∀ {n x}, x ∈ A.sub n S → f.app x = 0 → x = 0) (n) : A.h n S = E.h n S' := by
  have b (n) : rk (E.bounds n S') = rk (A.bounds n S) := by
    rw [← rk_map_eq (f := f) (X := A.bounds n S) fun _ h => i (A.bounds_le n S h).1]
    congr 1; ext; simp only [Cx.bounds, ← m, Lin.Sub.map_map, Lin.Sub.mem_map, Mat.comp_app]
    exact exists_congr fun x => and_congr_right fun h => by rw [c h]
  rw [Cx.h_eq_sub, Cx.h_eq_sub, b, b, ← m, rk_map_eq fun _ => i]

namespace Family
variable {F : Family Ω J Λ} {F' : Family Ω J' Λ} {F'' : Family Ω J'' Λ} {R : J → J' → Prop}

variable (F F' R) in
structure Match where
  f : Mat F.ι F'.ι
  g : Mat F'.ι F.ι
  left (x : F.ι → Ω.M) : g.app (f.app x) = x
  right (x : F'.ι → Ω.M) : f.app (g.app x) = x
  comm (x : F.ι → Ω.M) : F'.d.app (f.app x) = f.app (F.d.app x)
  move (a) (x : F.ι → Ω.M) : f.app (fun i => x (F.move a i)) = fun i => f.app x (F'.move a i)
  mem_iff {j n S S' x} : R S S' → (f.app x ∈ F'.sub j n S' ↔ x ∈ F.sub j n S)

def Iso.toMatch {F' : Family Ω J Λ} (e : F.Iso F') : F.Match F' Eq :=
  ⟨(e.twist 0).mat, (e.twist 0).inv, (e.twist 0).left, (e.twist 0).right, (e.twist 0).comm, by simp [e_move, sign_move], fun h => by simp [h, e.mem_iff]⟩

namespace Match
variable (m : F.Match F' R)

def symm : F'.Match F fun S' S => R S S' :=
  ⟨m.g, m.f, m.right, m.left, fun x => by rw [← m.left (F.d.app _), ← m.comm, m.right],
    fun a x => by rw [← m.left fun _ => _, m.move, m.right], fun h => by rw [← m.mem_iff h, m.right]⟩

def trans {R' R''} (m' : F'.Match F'' R') (h : ∀ S S'', R'' S S'' → ∃ S', R S S' ∧ R' S' S'') : F.Match F'' R'' :=
  ⟨m'.f.comp m.f, m.g.comp m'.g, by simp [left], by simp [right], by simp [m.comm, m'.comm], by simp [m.move, m'.move], fun r => by
    obtain ⟨_, a, b⟩ := h _ _ r; simp [m'.mem_iff b, m.mem_iff a]⟩

include m in
theorem h_eq [Ranked Ω] {S S'} (r : R S S') (j n) : (F.twist j).h n S = (F'.twist j).h n S' :=
  Kernel.h_eq_of_bijective (A := F.twist j) (E := F'.twist j) m.f (fun _ => m.comm _)
    (fun _ => le_antisymm (map_le_iff.2 fun _ => (m.mem_iff r).2) fun x h => ⟨_, (m.symm.mem_iff r).2 h, m.right x⟩)
    (fun {_ x} _ e => by rw [← m.left x, e, map_zero]) n

def coin {F : Family Ω (Finset I) Λ} {F' : Family Ω (Finset I') Λ} {R k k'} (m : F.Match F' R) (s : Form Ω Λ)
    (h : ∀ S S', R S S' → R (S.erase k) (S'.erase k') ∧ R (insert k S) (insert k' S')) : (F.coin s k).Match (F'.coin s k') R where
  f := .pair ((m.f.left _).comp .fst) (m.f.comp .snd)
  g := .pair ((m.g.left _).comp .fst) (m.g.comp .snd)
  left x := by ext (_ | _) <;> simp [m.left]
  right x := by ext (_ | _) <;> simp [m.right]
  comm x := by
    ext (_ | i)
    · simp [m.comm]
    · have e (c) := m.move (s.exp c) fun i => x (.inl (i, c))
      simp [m.comm, Mat.app_fun_add, ← Finset.sum_fn, e]
  move a x := by
    ext (p | _)
    · simp [m.move a fun i => x (.inl (i, p.2))]
    · simp [m.move a fun i => x (.inr i)]
  mem_iff {j n S S' x} r := by
    simp [m.mem_iff (h _ _ r).1, m.mem_iff (h _ _ r).2]
    exact fun _ _ => ⟨fun h i => by simpa [m.left] using app_mem m.g h i, app_mem m.f⟩

end Match
end Family

namespace Kernel
variable (K : Kernel Ω I Λ) {l : List I} {G G' : Cx Ω (Finset I)}

variable {K} in
theorem match_test {K' : Kernel Ω I' Λ} {G' R} (m : (K.act G).Match (K'.act G') R) (f : I ↪ I') (σ : I' → Form Ω Λ) (d : l.Nodup)
    (c : ∀ k ∈ l, k ∉ K.coins ∧ f k ∉ K'.coins) (h : ∀ k ∈ l, ∀ S S', R S S' → R (S.erase k) (S'.erase (f k)) ∧ R (insert k S) (insert (f k) S')) :
    Nonempty (((K.test (σ ∘ f) l).act G).Match ((K'.test σ (l.map f)).act G') R) := by
  induction l with
  | nil => exact ⟨m⟩
  | cons k l H =>
    simp only [List.forall_mem_cons, List.nodup_cons] at c h d
    exact ⟨((actCone (K.test (σ ∘ f) l) _ (by simp [d.1, c.1]) G).toMatch.trans (R'' := R) ((H d.2 c.2 h.2).some.coin _ h.1) (by simp)).trans
      (actCone (K'.test σ (l.map f)) _ (by simp [d.1, c.1]) G').toMatch.symm (by simp)⟩

variable (I') in
abbrev bare : Kernel Ω I' Λ :=
  { K with
    coins := ∅
    corner _ := ∅
    corner_subset _ := le_rfl
    support r := ⟨(K.support r).1, le_rfl⟩
    graded n S := ite_mem K.toTest fun m _ => m = n ∧ ∅ = S
    corner_move _ _ := rfl }

@[simp] theorem h_bare [Ranked Ω] : (K.bare I').h = K.h := rfl

theorem h_test_bare [Ranked Ω] (c : K.coins = ∅) (f : I ↪ I') (σ : I' → Form Ω Λ) (d : l.Nodup) (G : Cx Ω (Finset I')) {S₀ : Finset I'}
    (h : ∀ k ∈ l, f k ∉ S₀) (j n) : ((((K.bare I').test σ (l.map f)).act G).twist j).h n S₀ =
      (((K.test (σ ∘ f) l).act (G.comap (·.map f ∪ S₀) fun _ _ l => Finset.union_subset_union_left (Finset.map_subset_map.2 l))).twist j).h n ∅ := by
  have e (a) : K.corner a = ∅ := by simpa [c] using K.corner_subset a
  refine ((match_test (R := fun S S' => S' = S.map f ∪ S₀) ?_ f σ d (by simp [c]) ?_).some.h_eq (by simp) j n).symm
  · exact ⟨1, 1, by simp, by simp, by simp [Test.sign], by simp, fun r => by simp [r, c, e]⟩
  · rintro k m S _ rfl; simp [Finset.erase_union_distrib, h k m]

variable (G) (S : Finset I)

abbrev const (Λ) (E : Cx Ω J) (S : J) : Kernel Ω I Λ :=
  { E.amb with
    coins := ∅
    corner _ := ∅
    sub := E.oper.sub S
    corner_subset _ := le_rfl
    support r := ⟨E.amb.support r, le_rfl⟩
    d_mem := E.oper.d_mem
    graded n T h := by simpa using E.oper.graded (fun m _ => if m = n ∧ ∅ = T then 1 else 0) h
    move _ i := i
    box _ _ := True
    move_zero _ := rfl
    move_add _ _ _ := rfl
    deg_move _ _ := rfl
    corner_move _ _ := rfl
    d_move _ _ _ := rfl
    move_mem _ _ h := h
    box_move _ _ h := h
    d_box _ h := h
    box_mem _ _ _ h e _ := funext (e · trivial) ▸ h }

abbrev eval : Kernel Ω I Λ :=
  { ((const Λ G S).mul K).bare I with
    sub := (G.oper.comp K.oper).sub S
    d_mem := (G.oper.comp K.oper).d_mem
    graded n T h := by simpa only [ite_smul, one_smul, zero_smul] using (G.oper.comp K.oper).graded (fun m _ => if m = n ∧ ∅ = T then 1 else 0) h
    move_mem a x h := by
      simp only [Oper.comp, Oper.mem_apply, Test.oper, corner_move] at h ⊢
      exact ⟨fun i => K.move_mem a (h.1 i), fun b => by simpa only [corner_move] using h.2 (K.move a b)⟩
    box_mem j x y h e z := by
      simp only [Oper.comp, Oper.mem_apply, Test.oper] at h ⊢
      refine ⟨fun i => K.box_mem j (h.1 i) (fun b m => e (i, b) ⟨trivial, m⟩) fun b m => z (i, b) (m ·.2), fun b => ?_⟩
      by_cases m : K.box j b
      · simpa only [fun i => e (i, b) ⟨trivial, m⟩] using h.2 b
      · simp only [fun i => z (i, b) (m ·.2), fun_zero_mem] }

variable {K G S} in
theorem mem_eval {x : (G.degrees × G.ι) × K.κ → Ω.M} : x ∈ (K.eval G S).sub ↔
    (∀ i, (fun a => x (i, a)) ∈ K.sub) ∧ ∀ a m, (fun i => x ((m, i), a)) ∈ G.sub m.1 (S \ K.coins ∪ K.corner a) := by simp

theorem h_eval [Ranked Ω] (n j) : (K.eval G S).h n j = ((K.act G).twist j).h n S := by
  let F := (K.eval G S).spaces Unit
  let f : Mat F.ι (G.ι × K.κ) := .of fun x p => ∑ m, x ((m, p.1), p.2)
  have z {n x} (h : x ∈ F.sub j n ()) (m : G.degrees) (i a) (e : m.1 ≠ n - K.deg a) : x ((m, i), a) = 0 := mem_within.1 h.2 _ (by simp; omega)
  have e {n x} (h : x ∈ F.sub j n ()) (i a) : f.app x (i, a) = G.at' (fun p => x (p, a)) (n - K.deg a) i := by
    simp only [f, Mat.of_app, Cx.at']; split_ifs with c
    · exact Fintype.sum_eq_single _ fun m k => z h _ _ _ (k <| Subtype.ext ·)
    · exact Fintype.sum_eq_zero _ fun m => z h m i a (ne_of_mem_of_not_mem m.2 c)
  have k {n x} (h : x ∈ F.sub j n ()) (m a) : G.at' (fun p => x (p, a)) m ∈ G.sub m (S \ K.coins ∪ K.corner a) := by
    unfold Cx.at'; split; exacts [(mem_eval.1 h.1.1).2 a ⟨m, ‹m ∈ G.degrees›⟩, zero_mem _]
  refine h_eq_of_bijective (A := F.twist j) (E := (K.act G).twist j) f (fun {n x} h => funext fun (i, a) => ?_)
    (fun n => le_antisymm (map_le_iff.2 fun x h => ⟨mem_right.2 fun i => ?_, mem_inter.2 fun a => ?_⟩) fun x h => ?_) (fun {n x} h o => ?_) n
  · have d : ∑ m : G.degrees, G.d.app (G.at' (fun p => x (p, a)) (m - 1)) = G.d.app fun i => f.app x (i, a) := by
      rw [Finset.sum_coe_sort _ fun m => G.d.app (G.at' (fun p => x (p, a)) (m - 1)), Finset.sum_eq_single (n - K.deg a + 1)]
      · simp only [e h, add_sub_cancel_right]
      · intro m _ o; unfold Cx.at'; split
        · simp only [fun i => z h ⟨m - 1, ‹m - 1 ∈ G.degrees›⟩ i a (by simp; omega)]; exact map_zero _
        · exact map_zero _
      · rw [add_sub_cancel_right]; exact G.eq_zero_of_notMem (G.d_mem (k h _ a))
    simp only [Mat.of_app, ← d]
    simp only [f, F, Mat.of_app, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_apply, ← Finset.sum_fn, map_sum]
    erw [G.ambient_differential_apply]
  · simp only [f, Mat.of_app, ← Finset.sum_fn]
    exact sum_mem fun m _ => ⟨(mem_eval.1 h.1.1).1 (m, i), mem_within.2 fun a b => mem_within.1 h.1.2 _ (b ·.2)⟩
  · simpa only [Lin.Sub.mem_comap, Mat.pull_app, e h] using k h (n - K.deg a) a
  · have p := mem_right.1 h.1
    have q := mem_inter.1 h.2
    simp only [Lin.Sub.mem_comap, Mat.pull_app] at q
    refine Lin.Sub.mem_map.2 ⟨fun p => if p.1.1.1 = n - K.deg p.2 then x (p.1.2, p.2) else 0,
      ⟨⟨mem_eval.2 ⟨fun i => ite_mem K.toTest (fun m _ => i.1.1 = n - m) (p i.2).1, fun a m => ?_⟩,
        mem_within.2 fun i b => by simp [mem_within.1 (p i.1.2).2 i.2 (by simpa using b)]⟩, mem_within.2 fun i b => ite_eq_right (by simp at b; omega)⟩, funext fun (i, a) => ?_⟩
    · by_cases e : m.1 = n - K.deg a <;> simp [e, q]
    · simp only [f, Mat.of_app]
      rw [Finset.sum_coe_sort _ fun m => if m = n - K.deg a then x (i, a) else 0, Finset.sum_ite_eq']
      exact ite_eq_left_iff.2 fun m => congrFun (G.eq_zero_of_notMem (q a) m).symm i
  · ext ⟨⟨m, i⟩, a⟩
    by_cases c : m.1 = n - K.deg a
    · simpa [o, Cx.at', ← c] using (e h i a).symm
    · exact z h _ _ _ c

variable {K}

theorem Exact.eval [DecidableEq Λ] {j l} (h : K.Exact j l) : (K.eval G S).Exact j l := ⟨by simpa using fun _ _ _ => @h.sup, by simpa using fun _ _ _ => @h.inf⟩

theorem Only.eval {L} (o : K.Only L) : (K.eval G S).Only L := ⟨fun h => by simp [o.move h], fun h => by simp [o.box h]⟩

variable {G S}

theorem eval_mem {P : Class Ω} (k : P K.sub) (g : ∀ n, ∀ T ⊆ K.coins, P (G.sub n (S \ K.coins ∪ T))) : P (K.eval G S).sub :=
  P.inf (P.right k) (P.inter fun a => P.comap (P.pi fun _ => g _ _ (K.corner_subset a)))

theorem h_test_eval [Ranked Ω] (σ : I → Form Ω Λ) (d : l.Nodup) (c : ∀ k ∈ l, k ∉ K.coins)
    (g : ∀ n T T', (∀ k ∉ l, k ∈ T ↔ k ∈ T') → G.sub n T = G.sub n T') (g' : ∀ n T T', (∀ k ∉ K.coins, k ∈ T ↔ k ∈ T') → G'.sub n T = G'.sub n T') (j n) :
    ((((K.eval G S).test σ l).act G').twist j).h n S = (((K.test σ l).act (G'.mul G)).twist j).h n S := by
  have m : ((K.eval G S).act G').Match (K.act (G'.mul G)) fun T T' => T' = T ∧ ∀ k ∉ l, k ∈ T ↔ k ∈ S := by
    refine ⟨.pull fun p => (p.1.1, p.1.2, p.2), .pull fun p => ((p.1, p.2.1), p.2.2), by simp, by simp, (G.oper.compIso K.oper G').symm.comm, by simp, ?_⟩
    rintro j n _ T x ⟨rfl, r⟩
    have e (n a) := g n (T \ K.coins ∪ K.corner a) (S \ K.coins ∪ K.corner a) (by simp +contextual [r])
    have e' (n a) := g' n (T \ K.coins ∪ K.corner a) T fun k m => by simp [m, mt (K.corner_subset a ·) m]
    have f (a b : ℤ) : n - a - b = n - (b + a) := by ring
    simp [e, e', f, forall_and]; aesop
  have := (match_test m (.refl I) σ d (by simpa using c) (by rintro k m _ T ⟨rfl, r⟩; simp; grind)).some.h_eq (S := S) (S' := S) (by simp) j n
  rwa [show l.map (Function.Embedding.refl I) = l from l.map_id] at this

end Kernel
end SteinbergForms.Descent
