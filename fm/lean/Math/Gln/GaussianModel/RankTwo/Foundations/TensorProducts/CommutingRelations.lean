import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.IntegralComplements

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ μ α β : Type} [Finite ι] [Finite κ] [Finite μ] [Finite α] [Finite β]

structure Retraction (T : Set Site) (Q : K.Sub κ) where
  toFun : (κ → (Data.lin K).M) → κ → (Data.lin K).M
  mem (x) : toFun x ∈ sub Q
  fix {x} : x ∈ sub Q → toFun x = x
  integral {x} : x ∈ (ball 0 : K.Mod κ) → toFun x ∈ (ball 0 : K.Mod κ)
  rel {α ι : Type} [Finite α] [Finite ι] {R : K.Sub (α ⊕ ι)} (x : α → κ → _) (y : ι → κ → _) : On T R → (∀ k, (sub R).Rel (x · k) (y · k)) →
    ∀ k, (sub R).Rel (fun a => toFun (x a) k) fun i => toFun (y i) k

theorem nonempty_retraction {T : Set Site} (Q : K.Sub κ) (c : T.Countable) (q : On Tᶜ Q) : Nonempty (Retraction T Q) := by
  obtain ⟨C, o, s, d⟩ := exists_integral_compl_off (le_top (a := Q)) c q (On _).top
  have i : IsCompl Q C := ⟨disjoint_of_red d, codisjoint_iff.2 s⟩
  have j := isCompl_hom i sub
  have key {a b} (m : a ∈ sub Q) (n : b ∈ sub C) : projAlong j (a + b) = a := (projAlong_eq_iff j).2 ⟨m, by simpa⟩
  refine ⟨projAlong j, by simp, by simp, fun {x} m => ?_, fun {α ι} _ _ R x y r h k => ?_⟩
  · obtain ⟨X, l, e⟩ := exists_lat_le (lat Q ⊔ lat C)
    obtain rfl : X = ⊤ := eq_of_le_of_red_le le_top <| by
      rw [e, ← s, red_sup_of_disjoint d]
      refine le_trans ?_ (fib.sup_le _ _)
      simp only [lat, fib_inf_ball, fib_sub, le_rfl]
    obtain ⟨a, m', b, n, rfl⟩ := mem_sup.1 (l (lat_top.ge m))
    rw [key m'.1 n.1]; exact m'.2
  · have e : sub (R.left κ) = (sub R).tens (sub Q) ⊔ (sub R).tens (sub C) := by
      rw [← tens_top, ← s, tens_sup (On.indep_compl r q) (On.indep_compl r o)]; simp [tens]
    obtain ⟨a, m, b, n, e⟩ := mem_sup.1 (e.le (x := fun p => Sum.elim (x · p.2) (y · p.2) p.1) (by simpa [Lin.Sub.Rel] using h))
    rw [mem_tens] at m n
    have v i : projAlong j (fun k => Sum.elim (x · k) (y · k) i) = fun k => a (i, k) :=
      (congrArg _ (funext fun k => (congrFun e (i, k)).symm)).trans (key (m.2 i) (n.2 i))
    unfold Lin.Sub.Rel
    convert m.1 k with i
    rw [← congrFun (v i) k]; cases i <;> rfl

def spread (Y : K.Mod ι) (R : K.Sub (β ⊕ κ)) : K.Mod (ι × κ) :=
  (sub (span Y)).left κ ⊓ relImage (inter fun i : ι => (sub R).comap (.prod (.pull (i, ·)) (.pull (i, ·)))) (Y.left β)

variable {Y : K.Mod ι} {P : K.Sub (α ⊕ ι)} {R : K.Sub (β ⊕ κ)} {w : ι × κ → (Data.lin K).M}

theorem mem_spread : w ∈ spread Y R ↔ (∀ k, (fun i => w (i, k)) ∈ sub (span Y)) ∧
    ∃ y : ι → β → (Data.lin K).M, (∀ b, (y · b) ∈ Y) ∧ ∀ i, (sub R).Rel (y i) fun k => w (i, k) := by
  simp only [spread, mem_inf, mem_left, mem_relImage]
  refine and_congr_right' ((Equiv.curry ..).exists_congr fun y => and_congr_right' ?_)
  rw [Lin.Sub.Rel, mem_inter]; simp [Lin.Sub.Rel]; rfl

theorem mem_span_relImage_ball {y} : y ∈ sub (span ((sub P).relImage (ball 0))) ↔ ∃ x, (sub P).Rel x y := by simp

theorem swap_mem_spread (d : Indep P R) (h : w ∈ spread ((sub P).relImage (ball 0)) R) : (fun p => w p.swap) ∈ spread ((sub R).relImage (ball 0)) P := by
  obtain ⟨S, T, s, t, d, p, r⟩ := d.exists_countable
  obtain ⟨e₁⟩ := nonempty_retraction (R.map .fst) s (by sites)
  obtain ⟨e₂⟩ := nonempty_retraction P t (by sites)
  obtain ⟨e₃⟩ := nonempty_retraction (R.comap .inr) s (by sites)
  simp only [mem_spread, mem_span_relImage_ball, mem_relImage] at h ⊢
  obtain ⟨hw, y, hy, hr⟩ := h
  choose x hx hp using hy
  choose z₀ h₀ using hw
  have hp := e₁.rel (fun a b => x b a) y p hp
  simp only [fun i => e₁.fix (x := y i) (by rw [Hom.map_map]; exact mem_map_fst.2 ⟨_, hr i⟩)] at hp
  choose z₁ h₁ using fun a => mem_map_fst.1 ((Hom.map_map ..).le (e₁.mem (x · a)))
  have h₂ := e₂.rel (fun b => Sum.elim (fun a => e₁.toFun (x · a) b) (y · b)) (fun k => Sum.elim (z₁ · k) fun i => w (i, k)) r (Sum.rec h₁ hr)
  simp only [fun b => e₂.fix (hp b)] at h₂
  have p₂ k := mem_iff_rel.1 (e₂.mem (Sum.elim (z₁ · k) fun i => w (i, k)))
  have p₃ := e₃.rel (fun a k => z₀ k a - e₂.toFun (Sum.elim (z₁ · k) fun i => w (i, k)) (.inl a))
    (fun i k => w (i, k) - e₂.toFun (Sum.elim (z₁ · k) fun i => w (i, k)) (.inr i)) p fun k => (h₀ k).sub (p₂ k)
  have f i := e₃.fix (x := fun k => w (i, k) - e₂.toFun (Sum.elim (z₁ · k) fun i => w (i, k)) (.inr i)) <| by
    rw [Hom.map_comap, mem_comap_inr, ← sub_self (y i)]; exact (hr i).sub (h₂ (.inr i))
  simp only [f] at p₃
  refine ⟨fun i => ⟨_, hr i⟩, _, fun a => ?_, fun k => by convert (p₃ k).add (p₂ k); simp⟩
  refine ⟨e₁.toFun (x · a), e₁.integral (mem_ball_iff.2 fun b => mem_ball_iff.1 (hx b) a), ?_⟩
  rw [← zero_add (e₁.toFun _)]
  exact (mem_comap_inr.1 ((Hom.map_comap ..).le (e₃.mem _))).add (h₂ (.inl a))

theorem spread_comm (d : Indep P R) : spread ((sub P).relImage (ball 0)) R = (spread ((sub R).relImage (ball 0)) P).reindex (.prodComm κ ι) := by
  ext w; rw [mem_reindex]; exact ⟨swap_mem_spread d, swap_mem_spread d.symm⟩

theorem mem_spread_relComp {R : K.Sub (β ⊕ μ)} {R' : K.Sub (μ ⊕ κ)} (d : Indep (span Y) R) (d' : Indep (span Y) R') : w ∈ spread Y (R'.relComp R) ↔
    (∀ k, (fun i => w (i, k)) ∈ sub (span Y)) ∧ ∃ u ∈ spread Y R, ∀ i, (sub R').Rel (fun m => u (i, m)) fun k => w (i, k) := by
  simp only [mem_spread, Hom.map_relComp, rel_relComp]
  refine and_congr_right fun hw => ⟨fun ⟨y, hy, h⟩ => ?_, fun ⟨u, ⟨_, y, hy, h⟩, h'⟩ => ⟨y, hy, fun i => ⟨_, h i, h' i⟩⟩⟩
  choose u h h' using h
  obtain ⟨S, T, -, t, d, p, r⟩ := d.exists_countable
  obtain ⟨S', T', -, t', d', p', r'⟩ := d'.exists_countable
  obtain ⟨e⟩ := nonempty_retraction (span Y) (t.union t') (by sites)
  have h := e.rel (fun b i => y i b) (fun m i => u i m) (On.inl r) h
  have h' := e.rel (fun m i => u i m) (fun k i => w (i, k)) (On.inr r') h'
  simp only [fun b => e.fix (le_sub_span Y (hy b)), fun k => e.fix (hw k)] at h h'
  exact ⟨fun p => e.toFun (u · p.2) p.1, ⟨fun m => e.mem (u · m), y, hy, h⟩, h'⟩

theorem twist_spread (t : ℝ) : twist t (spread Y R) = spread (twist t Y) R := by simp [spread]
theorem move_spread (g) : move g (spread Y R) = spread (move g Y) (perm g R) := by simp [spread]
theorem span_spread : span (spread Y R) = span (spread (sub (span Y)) R) := by simp [spread]

end RankTwoForms.ValuedField
