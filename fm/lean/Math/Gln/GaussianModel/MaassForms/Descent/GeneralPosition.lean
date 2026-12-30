import Gln.GaussianModel.MaassForms.Descent.Basic
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.PointCalculus
import Gln.GaussianModel.Foundations.Galois.GeneralPosition.Main

noncomputable section
namespace Maass.Descent.GeneralPosition.General
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Places

section
variable {L L' : Lin} {Θ : L.Sub (Unit ⊕ Unit)} {Φ : L.Sub ((Unit ⊕ Unit) ⊕ Unit)} {X C : L.Sub Unit} {P : Class L}

def sheared (Θ : L.Sub (Unit ⊕ Unit)) (Φ : L.Sub ((Unit ⊕ Unit) ⊕ Unit)) (C : L.Sub Unit) : L.Sub Unit :=
  pack Φ (shear (Θ.comap (.pull Sum.swap)) C)

theorem sheared_mem (t : P Θ) (p : P Φ) (c : P C) : P (sheared Θ Φ C) := P.pack p (by unfold shear; in_class)

theorem map_sheared (φ : PHom P L') (t : P Θ) (p : P Φ) (c : P C) : φ (sheared Θ Φ C) = sheared (φ Θ) (φ Φ) (φ C) := by
  simp (disch := (intros; in_class)) only [sheared, pack, shear, φ.map_inf, φ.map_map, φ.map_comap]

theorem isPacking_map {ι : Type} [Finite ι] {Φ : L.Sub (ι ⊕ Unit)} (φ : PHom P L') (m : P Φ) (p : IsPacking Φ) : IsPacking (φ Φ) where
  source := ⟨φ (packBase Φ), by rw [← φ.map_map _ m, p.packs.map_fst, φ.map_pow (P.packBase m)]⟩
  target := by rw [← φ.map_map _ m, p.target, φ.map_top]
  functional := by simpa (disch := in_class) only [ker, φ.map_inf, φ.map_comap, φ.map_bot] using congr(φ $p.functional)
  injective := by simpa (disch := in_class) only [ker, φ.map_inf, φ.map_comap, φ.map_bot] using congr(φ $p.injective)

theorem turn_eq_relImage : turn Θ X = Θ.relImage X := by
  ext y; simp only [mem_turn, mem_relImage, Unique.forall_iff]; rfl

variable [Tensor L]

theorem rk_turn (t : IsPacking Θ) : rk (turn Θ X) = rk X := by rw [← turnEmb_apply t, Emb.rk_eq]

theorem rk_inf_sheared {S} (t : IsPacking Θ) (p : IsPacking Φ) (oX : On S X) (oC : On S C) (oΘ : On S Θ) (oΦ : On Sᶜ Φ) :
    2 * rk (X ⊓ sheared Θ Φ C) = rk (X ⊓ C ⊓ turn Θ (X ⊔ C)) + rk (X ⊓ C) := by
  have rel x z : (Θ.comap (.pull Sum.swap)).Rel x z ↔ Θ.Rel z x := by
    simp only [Lin.Sub.Rel, Lin.Sub.mem_comap, Mat.pull_app]; congr! 1; ext (_ | _) <;> rfl
  have zero z : (Θ.comap (.pull Sum.swap)).Rel 0 z ↔ z = 0 := ⟨fun r => (t.packs.zero_iff ((rel ..).1 r)).2 rfl, by rintro rfl; exact .zero⟩
  have pre Y : (Θ.comap (.pull Sum.swap)).relPreimage Y = turn Θ Y := by ext; simp only [turn_eq_relImage, mem_relImage, mem_relPreimage, rel]
  have e : X ⊓ sheared Θ Φ C = pack Φ (X.prod X ⊓ shear (Θ.comap (.pull Sum.swap)) C) := by
    rw [p.packs.pack_inf, show X.prod X = X.pow _ by ext; simp [Unique.forall_iff], p.packs.pack_pow (On.indep_compl oX oΦ).symm]
    simp [sheared]
  rw [e, p.rk_pack (On.indep_compl (by unfold shear; in_class) oΦ), rk_inf_shear zero, pre]; simp; ring

theorem rk_inf_sheared_le {S g} (t : IsPacking Θ) (p : IsPacking Φ) (oX : On S X) (oC : On S C) (oΘ : On S Θ) (oΦ : On Sᶜ Φ)
    (i : Indep (X ⊓ C) (perm g X ⊔ perm g C)) (r : rk C = 1 - rk X) :
    2 * rk (X ⊓ sheared Θ Φ C) ≤ 2 * rk (X ⊓ C) - rk (X ⊓ C) ^ 2 + dist (turn Θ X) (perm g X) + dist (turn Θ C) (perm g C) := by
  have a := (abs_le.1 (abs_rk_sub_le (X ⊓ C ⊓ (turn Θ X ⊔ turn Θ C)) (X ⊓ C ⊓ (perm g X ⊔ perm g C)))).2
  grw [dist_inf_inf, dist_self, dist_sup_sup, i.rk_inf, ← Hom.map_sup, Emb.rk_eq] at a
  rw [rk_inf_sheared t p oX oC oΘ oΦ, show turn Θ (X ⊔ C) = turn Θ X ⊔ turn Θ C by simp only [← turnEmb_apply t, Hom.map_sup]]
  rw [show rk (X ⊔ C) = 1 - rk (X ⊓ C) by linarith [rk_sup_add_inf X C]] at a; linarith
end

variable {Ω : Lin} [World Ω] [Sheaves Ω] [Places Ω] {k : SubField Ω} {X C : Ω.Sub Unit} {ε : ℝ} {U : Set Site}

def valHom (v : Ω.Place) : PHom (Neutral : Class Ω) (Fib v) :=
  ⟨fun X => val v X, val_inf v, fun f _ => val_map v f, fun f _ => val_comap v f⟩

theorem val_turn {Θ} (n : Neutral Θ) (t : IsPacking Θ) (v : Ω.Place) (X : Ω.Sub Unit) : val v (turn Θ X) = turn (val v Θ) (val v X) := by
  have t' : IsPacking (val v Θ) := isPacking_map (valHom v) n t
  refine (val v).eq_of_ge ?_ (by simp [rk_turn t, rk_turn t'])
  simp only [turn_eq_relImage]
  refine (val v).relImage_le (by simp [t.auto.map_fst]) ?_
  rw [show (val v Θ).comap .inr = ⊥ from le_bot_iff.1 fun y m => by simpa using (t'.packs.zero_iff (x := 0) (y := y) (by simpa using m)).1 rfl]
  simp

variable (h : k.Rich) (n : k.toClass ≤ Neutral)
include h n

theorem improve (x : old k X) (c : k C) (r : rk C = 1 - rk X) (e : 0 < ε) : ∃ C', k C' ∧ rk C' = 1 - rk X ∧
    ∀ v : Ω.Place, rk (val v X ⊓ val v C') ≤ rk (val v X ⊓ val v C) - rk (val v X ⊓ val v C) ^ 2 / 2 + ε := by
  obtain ⟨S₀, c₀, oX₀, oC₀⟩ := Site.exists_large ((eventually_on X).and (eventually_on C))
  obtain ⟨g, -, dis⟩ := exists_copies ℕ Set.countable_empty c₀ c₀ (by simp)
  obtain ⟨Θ, m, -, t, d⟩ := h.exists_swap_family (ι := fun _ : Bool => Unit) (X := fun b => bif b then X else C)
    (by rintro (_ | _); exacts [le_baseConstantPart c, x]) (g 0) Set.countable_empty (by simp) e
  obtain ⟨S, cS, oX, oC, oΘ⟩ := Site.exists_large ((eventually_on X).and ((eventually_on C).and (eventually_on Θ)))
  obtain ⟨Φ, p, m', oΦ⟩ := h.ample.exists_packing (Unit ⊕ Unit) cS
  refine ⟨sheared Θ Φ C, sheared_mem (P := k.toClass) m m' c, ?_, fun v => ?_⟩
  · have := rk_inf_sheared t p (Class.top _) oC oΘ oΦ
    simp [← turnEmb_apply t] at this; linarith
  · have a := rk_inf_sheared_le (Θ := val v Θ) (Φ := val v Φ) (g := g 0) (isPacking_map (valHom v) (n m) t) (isPacking_map (valHom v) (n m') p)
      (on_val v oX) (on_val v oC) (on_val v oΘ) (on_val v oΦ)
      (On.indep (Class.inf _ (on_val v oX₀) (on_val v oC₀)) (Class.sup _ (On.image (on_val v oX₀) _) (On.image (on_val v oC₀) _)) (dis 0))
      (by simpa)
    simp only [← val_turn (n m) t, ← val_perm] at a
    grw [(val v).dist_le, (val v).dist_le] at a
    rw [show val v (sheared Θ Φ C) = sheared (val v Θ) (val v Φ) (val v C) from map_sheared (valHom v) (n m) (n m') (n c)]
    have d₁ := d true; have d₂ := d false
    simp only [Bool.cond_true, Bool.cond_false] at d₁ d₂; linarith

theorem exists_general (x : old k X) (e : 0 < ε) : ∃ C, k C ∧ rk C = 1 - rk X ∧ ∀ v : Ω.Place, rk (val v X ⊓ val v C) ≤ ε := by
  wlog e1 : ε ≤ 1 generalizing ε
  · obtain ⟨C, c, r, l⟩ := this one_pos le_rfl
    exact ⟨C, c, r, fun v => by linarith [l v]⟩
  have (m : ℕ) : ∃ C, k C ∧ rk C = 1 - rk X ∧ ∀ v : Ω.Place, rk (val v X ⊓ val v C) ≤ max ε (1 - m * (ε ^ 2 / 16)) := by
    induction m with
    | zero =>
      obtain ⟨C, c, -, r⟩ := h.ample.exists_rk (t := 1 - rk X) Set.countable_empty (sub_nonneg.2 (rk_le_one _)) (by simp)
      exact ⟨C, c, r, fun v => le_max_of_le_right (by simpa using rk_le_one _)⟩
    | succ m ih =>
      obtain ⟨C, c, r, l⟩ := ih
      obtain ⟨C', c', r', l'⟩ := improve h n x c r (ε := ε ^ 2 / 16) (by positivity)
      refine ⟨C', c', r', fun v => (l' v).trans ?_⟩
      obtain s | s := le_total (rk (val v X ⊓ val v C)) (ε / 2)
      · exact le_max_of_le_left (by nlinarith [sq_nonneg (rk (val v X ⊓ val v C))])
      · obtain b | b := le_max_iff.1 (l v)
        exacts [le_max_of_le_left (by nlinarith), le_max_of_le_right (by push_cast; nlinarith)]
  obtain ⟨m, big⟩ := exists_nat_gt (1 / (ε ^ 2 / 16))
  obtain ⟨C, c, r, l⟩ := this m
  exact ⟨C, c, r, fun v => (l v).trans (max_le le_rfl (by linarith [(div_lt_iff₀ (by positivity)).1 big]))⟩

theorem exists_near_complement (x : old k X) (cU : U.Countable) (o : On Uᶜ X) (e : 0 < ε) : ∃ S, k S ∧ On Uᶜ S ∧ rk S = 1 - rk X ∧
    ∀ v : Ω.Place, rk (val v X ⊓ val v S) ≤ ε ∧ 1 - rk (val v X ⊔ val v S) ≤ ε := by
  obtain ⟨C, c, r, l⟩ := exists_general h n x e
  obtain ⟨g, fix, off⟩ := exists_perm_off cU o C
  refine ⟨_, k.perm_mem g c, off, by simpa, fun v => ?_⟩
  have a : rk (val v X ⊓ val v (perm g C)) ≤ ε := by rw [← fix, val_perm, val_perm, ← Hom.map_inf, Emb.rk_eq]; exact l v
  have := rk_sup_add_inf (val v X) (val v (perm g C))
  simp only [Spec.rk_eq, Emb.rk_eq] at this
  exact ⟨a, by linarith⟩

end Maass.Descent.GeneralPosition.General
