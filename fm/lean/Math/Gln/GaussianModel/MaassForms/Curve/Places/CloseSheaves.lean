import Gln.GaussianModel.Foundations.Sheaves.Slopes.Defs
import Gln.GaussianModel.Foundations.Sheaves.MonoidAction
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism

noncomputable section

namespace Maass.Curve.Actual

open GaussianFoundations Lin.Sub Sheaf

variable {Ω : Lin} [World Ω] [Sheaves Ω] {ι κ : Type} [Finite ι] [Finite κ] {F F' G G' H : Ω.Sheaf ι} {ε δ η η' w : ℝ}

structure Close (ε : ℝ) (F G : Ω.Sheaf ι) : Prop where
  sat_eq : sat F = sat G
  le : len F G + len G F ≤ ε

namespace Close

theorem refl (F : Ω.Sheaf ι) : Close 0 F F := ⟨rfl, by simp⟩

variable (h : Close ε F G)
include h

theorem mono (l : ε ≤ δ) : Close δ F G := ⟨h.1, h.2.trans l⟩
theorem symm : Close ε G F := ⟨h.1.symm, by linarith [h.2]⟩
theorem len_le : len F G ≤ ε := by linarith [h.2, len_nonneg h.1.ge]
theorem nonneg : 0 ≤ ε := (len_nonneg h.1.le).trans h.len_le
theorem height_le : height F ≤ height G + ε := by linarith [h.2, len_nonneg h.1.le, len_swap F G]
theorem trans (k : Close δ G H) : Close (ε + δ) F H :=
  ⟨h.1.trans k.1, by linarith [h.2, k.2, len_triangle h.1.le k.1.le, len_triangle k.1.ge h.1.ge]⟩
theorem inf (k : Close δ F' G') : Close (ε + δ) (F ⊓ F') (G ⊓ G') :=
  ⟨by simp [h.1, k.1], by linarith [h.2, k.2, len_inf_inf h.1.le k.1.le, len_inf_inf h.1.ge k.1.ge]⟩
theorem sup (k : Close δ F' G') : Close (ε + δ) (F ⊔ F') (G ⊔ G') :=
  ⟨by simp [h.1, k.1], by linarith [h.2, k.2, len_sup_sup h.1.le k.1.le, len_sup_sup h.1.ge k.1.ge]⟩
protected theorem map (f : Mat ι κ) : Close ε (F.map f) (G.map f) := ⟨by simp [h.1], by linarith [h.2, len_map_le f h.1.le, len_map_le f h.1.ge]⟩
protected theorem comap (f : Mat κ ι) : Close ε (F.comap f) (G.comap f) :=
  ⟨by simp [h.1], by linarith [h.2, len_comap_le f h.1.le, len_comap_le f h.1.ge]⟩
protected theorem move (g) : Close ε (move g F) (move g G) := ⟨by simp [h.1], by simpa using h.2⟩
protected theorem left (κ : Type) [Finite κ] : Close (Nat.card κ * ε) (F.left κ) (G.left κ) :=
  ⟨by simp [h.1], by rw [len_left, len_left, ← mul_add]; gcongr; exact h.2⟩

theorem H0_le (w) : H0 ⊥ F w ≤ H0 ⊥ G w + ε := by
  have := H0_subadd bot_le (le_sup_right (a := F) (b := G)) w
  rw [H0_torsion (le_sup_right (a := F)) (by simp [h.1]), ← len] at this
  linarith [H0_sub_le bot_le (le_sup_left (a := F) (b := G)) w, h.len_le]

end Close

protected theorem Close.pow {I J : Ω.Sheaf Unit} (h : Close ε I J) (κ : Type) [Finite κ] : Close (Nat.card κ * ε) (I.pow κ) (J.pow κ) :=
  ⟨by simp [h.1], by rw [len_pow, len_pow, ← mul_add]; gcongr; exact h.2⟩

def Presented (w η : ℝ) (F : Ω.Sheaf ι) : Prop :=
  ∃ (κ : Type) (_ : Finite κ) (Z : Ω.Sub κ) (g : Mat κ ι), Bdl Z ∧ (sheaf Z).map g = F ∧ H1 ⊥ (sheaf Z ⊓ ker g) w ≤ η

theorem images_iff_presented (w) : images ⊤ F ↔ ∃ η, Presented w η F :=
  ⟨fun ⟨_, _, Z, g, _, b, e⟩ => ⟨_, _, _, Z, g, b, e, le_rfl⟩, fun ⟨_, _, _, Z, g, b, e, _⟩ => ⟨_, _, Z, g, trivial, b, e⟩⟩

theorem presented_sheaf {X : Ω.Sub ι} (b : Bdl X) : Presented w 0 (sheaf X) := ⟨ι, ‹_›, X, 1, b, by simp⟩

namespace Presented

variable (h : Presented w η F)
include h

theorem mono (l : η ≤ η') : Presented w η' F := let ⟨_, _, Z, g, b, e, h⟩ := h; ⟨_, _, Z, g, b, e, h.trans l⟩

theorem fibre {G : Ω.Sheaf κ} (k : Presented w η' G) (g : Mat ι κ) : Presented w (η + η') (F ⊓ G.comap g) := by
  obtain ⟨_, _, X, f, b, rfl, l⟩ := h
  obtain ⟨_, _, Y, f', b', rfl, l'⟩ := k
  refine ⟨_, inferInstance, X.prod Y ⊓ ker (f'.comp .snd - (g.comp f).comp .fst), f.comp .fst, by in_class, ?_⟩
  rw [sheaf_inf (by in_class) (by in_class), sheaf_prod b b', sheaf_ker]
  refine ⟨?_, le_of_eq_of_le ?_ (add_le_add l l')⟩
  · ext x; simp only [mem_map, mem_inf, mem_prod, mem_comap, mem_bot, Mat.sub_app, Mat.comp_app, Mat.pull_app, sub_eq_zero]
    exact ⟨fun ⟨z, h, e⟩ => ⟨⟨_, h.1.1, e⟩, _, h.1.2, e ▸ h.2⟩, fun ⟨⟨y, h, e⟩, z, h', e'⟩ => ⟨Sum.elim y z, by simp [*]⟩⟩
  · rw [← H1_prod bot_le bot_le]; congr 1 <;> ext x
    · simp [funext_iff]
    · by_cases z : (f.app fun k => x (.inl k)) = 0 <;> simp [z, and_assoc]

protected theorem left (κ : Type) [Finite κ] : Presented w (Nat.card κ * η) (F.left κ) := by
  let := Fintype.ofFinite κ
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, left, inter]
  induction (Finset.univ : Finset κ) using Finset.cons_induction with
  | empty => simpa using presented_sheaf (w := w) (X := (⊤ : Ω.Sub (ι × κ))) Bdl.top
  | cons k s n ih => rw [Finset.inf_cons, inf_comm]; exact (ih.fibre h _).mono (by simp [add_mul])

protected theorem map (f : Mat ι κ) (i : ∀ x ∈ F, f.app x = 0 → x = 0) : Presented w η (F.map f) := by
  obtain ⟨_, _, X, g, b, rfl, l⟩ := h
  refine ⟨_, _, X, f.comp g, b, (map_map ..).symm, le_of_eq_of_le ?_ l⟩
  congr 1; ext x; simp only [mem_inf, mem_comap, mem_bot, Mat.comp_app]
  exact and_congr_right fun m => ⟨i _ ⟨x, m, rfl⟩, fun e => by simp [e]⟩

end Presented

variable {K N Q : Ω.Sub Unit} {S : Set Site}

theorem exists_of_spectator {Θ : Ω.Sub (κ ⊕ Unit)} (n : Neutral Θ) (q : Bdl Q) (i : GraphIso Θ ⊥ (Q.pow κ) ⊥ ⊤) (a : Apart (sheaf Q) F)
    (c : Close ε (F ⊓ (sheaf Q).pow ι) G) (p : Presented w η G) : ∃ H, Close (Nat.card κ * ε) F H ∧ Presented w (Nat.card κ * η) H := by
  have j : GraphIso (sheaf Θ) ⊥ ((sheaf Q).pow κ) ⊥ ⊤ := by
    constructor <;> simp only [← sheaf_map _ n, ← sheaf_comap _ n.1, i.1, i.2, i.3, i.4, sheaf_bot, sheaf_top, sheaf_pow q]
  obtain ⟨Θ, b, j, f⟩ : ∃ Θ : Ω.Sub (κ ⊕ Unit), Bdl Θ ∧ GraphIso (sheaf Θ) ⊥ ((sheaf Q).pow κ) ⊥ ⊤ ∧ Apart F (sheaf Θ) := by
    obtain ⟨S, T, -, t, d, l, l'⟩ := a.exists_countable
    obtain ⟨R, r, o⟩ := exists_lies (sheaf Θ)
    obtain ⟨g, e, d⟩ := Lies.exists_move l t d r
    refine ⟨perm g Θ, Invariant.bdl_perm g n.1, ?_, by simpa using Lies.apart l' (Lies.image o g) d⟩
    rw [← e]; simpa using j.hom (move g)
  have fst := product_map .fst f
  have snd := product_map .snd f
  rw [j.source, product_sheaf f, ← sheaf_pow q, product_sheaf (by rw [sheaf_pow q]; have := a.symm; apart), sheaf_pow q] at fst
  rw [j.target, product_sheaf f, product_top] at snd
  let k : Mat (ι × (κ ⊕ Unit)) (ι × κ) := Mat.fst.right ι
  let h : Mat (ι × (κ ⊕ Unit)) ι := .pull (·, .inr ())
  refine ⟨((sheaf Θ).right ι ⊓ (G.left κ).comap k).map h, ?_, ?_⟩
  · convert ((Close.refl ((sheaf Θ).right ι)).inf ((c.left κ).comap k)).map h using 1
    · simp
    rw [show (F ⊓ (sheaf Q).pow ι).left κ = F.tens ((sheaf Q).pow κ) by ext; simp only [mem_left, mem_inf, mem_pow, mem_tens, forall_and]; exact and_congr_right' forall_comm, fst]
    ext x; constructor
    · intro m
      obtain ⟨z, r, e⟩ := snd.le (x := fun q => x q.1) (by simpa)
      exact ⟨z, ⟨r.2, z, r, rfl⟩, funext fun i => by simpa [h] using congrFun e (i, ())⟩
    · rintro ⟨z, ⟨r, z', r', e⟩, rfl⟩
      convert (mem_tens.1 r').1 (.inr ()) using 1; ext i
      have := (j.mem_slack (y := fun _ => z (i, .inr ()) - z' (i, .inr ()))).2 (by
        convert (mem_iff_rel.1 (mem_right.1 r i)).sub (mem_iff_rel.1 (mem_right.1 r'.2 i)) using 1
        ext a; simpa [k, eq_sub_iff_add_eq] using congrFun e (i, a))
      simpa [h, funext_iff, sub_eq_zero] using this
  · rw [← sheaf_right b]
    refine (((presented_sheaf (Bdl.right b)).fibre (p.left κ) k).map h fun z m e => ?_).mono (by simp)
    rw [sheaf_right b] at m
    have e i : z (i, .inr ()) = 0 := by simpa [h] using congrFun e i
    ext ⟨i, a | _⟩
    · exact congrFun (mem_bot.1 ((j.mem_kernel (x := fun a => z (i, .inl a))).2 (by simpa only [e] using! mem_iff_rel.1 (mem_right.1 m.1 i)))) a
    · exact e i

def layer (K N : Ω.Sub Unit) (F : Ω.Sheaf ι) : Ω.Sheaf ι := F ⊓ (sheaf N).pow ι ⊔ (sheaf K).pow ι

theorem rk_height_inf (b : Bdl Q) (o : On S Q) (f : Lies Sᶜ F) :
    rk (sat (F ⊓ (sheaf Q).pow ι)) = rk Q * rk (sat F) ∧ height (F ⊓ (sheaf Q).pow ι) = rk (sat F) * ht Q + rk Q * height F := by
  have a := Lies.apart_compl (lies_sheaf o) f
  rw [← sheaf_smul a, rk_smul a, height_smul a]; simp [b]

variable (k : Bdl K) (n : Neutral N) (l : K ≤ N) (ok : On S K) (on : On S N)
include k n l ok on

theorem rk_height_layer (f : Lies Sᶜ F) : rk (sat (layer K N F)) = (rk N - rk K) * rk (sat F) + Nat.card ι * rk K ∧
    height (layer K N F) = (rk N - rk K) * height F + (Nat.card ι - rk (sat F)) * ht K := by
  have e : F ⊓ (sheaf N).pow ι ⊓ (sheaf K).pow ι = F ⊓ (sheaf K).pow ι := by
    rw [inf_assoc, inf_of_le_right (a := (sheaf N).pow ι) (pow_mono (sheaf_mono n.1 l))]
  have a := height_sup_add_inf (F ⊓ (sheaf N).pow ι) ((sheaf K).pow ι)
  have b := rk_sup_add_inf (sat (F ⊓ (sheaf N).pow ι)) (sat ((sheaf K).pow ι))
  rw [← Hom.map_sup, ← Hom.map_inf] at b
  simp only [e, rk_height_inf k ok f, rk_height_inf n.1 on f, n.2, height_pow, height_sheaf k, Lax.map_pow, rk_pow, sat_sheaf k] at a b
  rw [layer]; constructor <;> linarith

theorem close_layer (f : Lies Sᶜ F) (q : Neutral Q) (oq : On S Q) (z : K ⊓ Q = ⊥) {V : Ω.Div} (p : 0 ≤ V)
    (c : Close δ (sheaf K ⊔ sheaf Q) (sheaf K ⊔ sheaf N ⊓ ideal V)) :
    Close (2 * Nat.card ι * δ + rk Q * (rk (sat F) * ddeg V - len F ((ideal V).pow ι))) (F ⊓ (sheaf Q).pow ι) (layer K N F ⊓ (sheaf Q).pow ι) := by
  have s : K ⊔ Q = N := by simpa [k, q.1, n.1, l] using c.1
  have u : rk N - rk K = rk Q := by have := rk_sup_add_inf K Q; rw [s, z, rk_bot] at this; linarith
  have le : F ⊓ (sheaf Q).pow ι ≤ layer K N F ⊓ (sheaf Q).pow ι :=
    le_inf (le_sup_of_le_left (inf_le_inf_left _ (pow_mono (sheaf_mono n.1 (s ▸ le_sup_right))))) inf_le_right
  obtain ⟨r₁, h₁⟩ := rk_height_inf q.1 oq f
  obtain ⟨r₂, h₂⟩ := rk_height_layer k n l ok on f
  refine ⟨sat_eq_of_rk_le le ?_, ?_⟩
  · have := rk_sup_add_inf (sat (layer K N F)) (sat ((sheaf Q).pow ι))
    have e : sat (layer K N F) ⊔ sat ((sheaf Q).pow ι) = N.pow ι := by simp [layer, k, q.1, n.1, sup_assoc, ← pow_sup, s]
    rw [e, ← Hom.map_inf, r₂, u, Lax.map_pow, sat_sheaf q.1, rk_pow, rk_pow] at this
    rw [r₁]; nlinarith
  have a := ((Close.refl (F ⊓ (sheaf N).pow ι)).sup (c.pow ι)).height_le
  have ap {F : Ω.Sheaf ι} (f : Lies Sᶜ F) := Lies.apart_compl (lies_sheaf on) f
  have m : Lies Sᶜ ((ideal V).pow ι) := (Lies _).pow (lies_ideal V)
  have e : F ⊓ (sheaf N).pow ι ⊔ (sheaf K ⊔ sheaf N ⊓ ideal V).pow ι = layer K N (F ⊔ (ideal V).pow ι) := by
    rw [layer, ← sheaf_smul (ap ((Lies _).sup f m)), (ap f).smul_sup (ap m), sheaf_smul (ap f), sheaf_smul (ap m), pow_sup, pow_inf,
      sup_assoc, sup_comm ((sheaf K).pow ι), inf_comm ((sheaf N).pow ι)]
  rw [e, (rk_height_layer k n l ok on ((Lies _).sup f m)).2, pow_sup, ← sup_assoc, ← layer, u] at a
  have b := c.symm.height_le
  rw [show sheaf K ⊔ sheaf N ⊓ ideal V = layer K N (ideal V) by rw [layer, pow_unit, pow_unit]; ac_rfl,
    (rk_height_layer k n l ok on (lies_ideal V)).2, height_sheaf_sup k q.1, z, q.2, height_ideal p, u] at b
  have d := height_sup_add_inf (layer K N F) ((sheaf Q).pow ι)
  rw [h₂, u, height_pow, height_neutral q] at d
  rw [len_of_le le, len_of_ge le, h₁, q.2, len, height_pow, height_ideal p]
  simp at a b
  nlinarith [mul_le_mul_of_nonneg_left b (sub_nonneg.2 (rk_le_card (sat F))), mul_nonneg (rk_nonneg (sat F)) c.nonneg]

end Maass.Curve.Actual
