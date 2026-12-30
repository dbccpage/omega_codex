import Gln.GaussianModel.RationalPoints.Construction.Reading.OperatorGraphs
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub Lin.Map
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ μ U : Type} [Finite ι] [Finite κ] [Finite μ] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (W : FlatSheaf k U K) {x v : U} {Y : K.Sub ι} {f f' : K.Map ι κ}

theorem ht_image_le (h : (W.Fin x).HasMap f) (y : W.Fin x Y) : W.ht x (f.image Y) ≤ W.ht x Y + W.ht x f.graph := by
  have e : f.image Y = (Y.comap .fst ⊓ f.graph).map .snd := by
    ext z; simp only [mem_image, mem_map, mem_inf, mem_graph, mem_comap, Mat.pull_app]
    exact ⟨fun ⟨w, m, e⟩ => ⟨Sum.elim w z, ⟨m, e⟩, rfl⟩, fun ⟨w, m, e⟩ => ⟨_, m.1, m.2.trans e⟩⟩
  grw [e, W.ht_map_le _ (Class.inf _ (Class.comap _ y) h), W.ht_inf_le (Class.comap _ y) h, W.ht_comap_le _ y]

theorem bil_image_of_neutral {g : K.Map κ ι} (a : (W.Neutral x ⊓ W.Fin v).HasMap f) (b : (W.Neutral x ⊓ W.Fin v).HasMap g)
    (y : (W.Fin x ⊓ W.Fin v) Y) (e : ∀ z ∈ Y, g (f z) = z) : (W.form (f.image Y)).bil x v = (W.form Y).bil x v := by
  have key {ι κ} [Finite ι] [Finite κ] {f : K.Map ι κ} {Y} (a : (W.Neutral x ⊓ W.Fin v).HasMap f) (y : (W.Fin x ⊓ W.Fin v) Y) (t : ℝ) :
      W.form (f.image Y) (v + t • x) ≤ W.form Y (v + t • x) + W.ht v f.graph := by
    have p : (W.Fin _).HasMap f := W.fin_add a.2 (W.fin_smul t (W.fin_of_neutral a.1))
    have q := W.fin_add y.2 (W.fin_smul t y.1)
    rw [W.form_eq q, W.form_eq (p.image q), ← W.ht_add_neutral a.2 (W.neutral_smul t a.1)]; exact W.ht_image_le p q
  have l := key a y
  have r := key b (Class.HasMap.image (f := f) ⟨W.fin_of_neutral a.1, a.2⟩ y)
  rw [show g.image (f.image Y) = Y by ext; simp; grind] at r
  simp only [Form.apply_add, Form.apply_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, Form.bil_comm _ v] at l r
  by_contra n
  obtain ⟨t, h⟩ : ∃ t, t * ((W.form (f.image Y)).bil x v - (W.form Y).bil x v) = (W.ht v f.graph + W.ht v g.graph) / 4 + 1 :=
    ⟨_, div_mul_cancel₀ _ (sub_ne_zero.2 n)⟩
  linarith [l t, r (-t)]

def shear (a : Mat μ ι) (b : Mat κ μ) (f : K.Map ι κ) : K.Map μ μ := 1 + (ofMat b).comp (f.comp (ofMat a))

omit [Ranked K] in
@[simp] theorem shear_apply (a : Mat μ ι) (b : Mat κ μ) (z) : shear a b f z = z + b.app (f (a.app z)) := by simp [shear]

omit [Ranked K] in
theorem hasMap_shear {C : Class K} (h : C.HasMap f) {a : Mat μ ι} {b} : C.HasMap (shear a b f) := .add .one (.comp (.ofMat _) (h.comp (.ofMat _)))

variable (x v) in
structure Tame (f : K.Map ι κ) : Prop where
  fin : (W.Fin x ⊓ W.Fin v).HasMap f
  bil_eq {μ : Type} [Finite μ] (a : Mat μ ι) (b : Mat κ μ) {Y : K.Sub μ} : (∀ z : κ → K.M, a.app (b.app z) = 0) → (W.Fin x ⊓ W.Fin v) Y →
    (W.form ((shear a b f).image Y)).bil x v = (W.form Y).bil x v

namespace Tame
variable {W}

theorem symm (h : W.Tame x v f) : W.Tame v x f := ⟨⟨h.1.2, h.1.1⟩, fun a b _ e y => by simpa only [Form.bil_comm _ v] using h.2 a b e ⟨y.2, y.1⟩⟩

theorem of_neutral (h : (W.Neutral x ⊓ W.Fin v).HasMap f) : W.Tame x v f :=
  ⟨⟨W.fin_of_neutral h.1, h.2⟩, fun a b _ e y => W.bil_image_of_neutral (g := shear a b (-f)) (hasMap_shear h) (hasMap_shear h.neg) y (by simp [e])⟩

theorem ofMat (m : Mat ι κ) : W.Tame x v (ofMat m) := of_neutral (.ofMat _)

theorem ofMatrix (m : Matrix κ ι k) : W.Tame x v (ofMatrix m) := of_neutral ⟨Class.hasMap_ofMatrix _ m, Class.hasMap_ofMatrix _ m⟩

theorem add (h : W.Tame x v f) (h' : W.Tame x v f') : W.Tame x v (f + f') := ⟨h.1.add h'.1, fun a b Y e y => by
  rw [← h.2 a b e y, ← h'.2 a b e ((hasMap_shear h.1).image y), ← image_comp]; congr 5; ext1; simp [e, add_assoc]⟩

theorem comp {g : K.Map κ μ} (h' : W.Tame x v g) (h : W.Tame x v f) : W.Tame x v (g.comp f) := ⟨h'.1.comp h.1, fun {ν} _ a b Y e y => by
  have inl {Y : K.Sub ν} y := W.bil_image_of_neutral (x := x) (v := v) (Y := Y) (f := .ofMat (.inl (κ := κ))) (.ofMat _) (.ofMat .fst) y (by simp)
  have y₁ := (Class.HasMap.ofMat (.inl (κ := κ))).image y
  have y₂ := (hasMap_shear h.1 (a := a.comp .fst) (b := .inr)).image y₁
  have y₃ := (hasMap_shear h'.1 (a := .snd) (b := Mat.inl.comp b)).image y₂
  rw [← inl ((hasMap_shear (h'.1.comp h.1)).image y), ← inl y, ← h.2 (a.comp .fst) .inr (by simp [← Pi.zero_def]) y₁,
    ← h'.2 .snd (Mat.inl.comp b) (by simp [← Pi.zero_def]) y₂, ← h.2 (a.comp .fst) (-.inr) (by simp [← Pi.zero_def]) y₃]
  simp only [← image_comp]; congr 5; ext z (i | i) <;> simp [← Pi.add_def, e]⟩

theorem sum {β : Type} (s : Finset β) {f : β → K.Map ι κ} (h : ∀ b, W.Tame x v (f b)) : W.Tame x v (∑ b ∈ s, f b) :=
  Finset.sum_induction _ _ (fun _ _ => add) (ofMat_zero (L := K) (ι := ι) (κ := κ) ▸ ofMat 0) fun b _ => h b

theorem pair {g : K.Map ι μ} (h : W.Tame x v f) (h' : W.Tame x v g) : W.Tame x v (f.pair g) := by
  convert ((ofMat .inl).comp h).add ((ofMat .inr).comp h'); ext z (i | i) <;> simp

theorem copair {g : K.Map μ κ} (h : W.Tame x v f) (h' : W.Tame x v g) : W.Tame x v (f.copair g) := by
  convert (h.comp (ofMat .fst)).add (h'.comp (ofMat .snd)); ext; simp

theorem bil_image {g : K.Map κ ι} (h : W.Tame x v f) (h' : W.Tame x v g) (y : (W.Fin x ⊓ W.Fin v) Y) (e : ∀ z ∈ Y, g (f z) = z) :
    (W.form (f.image Y)).bil x v = (W.form Y).bil x v := by
  have y₁ := (Class.HasMap.ofMat (.inl (κ := κ))).image y
  rw [← W.bil_image_of_neutral (f := .ofMat (.inr (ι := ι))) (.ofMat _) (.ofMat .snd) (h.1.image y) (by simp),
    ← W.bil_image_of_neutral (f := .ofMat (.inl (κ := κ))) (.ofMat _) (.ofMat .fst) y (by simp), ← h.2 .fst .inr (by simp [← Pi.zero_def]) y₁,
    ← h'.2 .snd (-.inl) (by simp [← Pi.zero_def]) ((hasMap_shear h.1 (a := .fst) (b := .inr)).image y₁)]
  simp only [← image_comp]; congr 4; ext w
  simp only [mem_image]; refine exists_congr fun z => and_congr_right fun m => Eq.congr_left ?_
  ext (i | i) <;> simp [e z m]

end Tame

variable (x v) in
def tame : Subalgebra k (Module.End k K.M) where
  carrier := {r | ∃ F : K.Map Unit Unit, W.Tame x v F ∧ ∀ z, F z = fun i => r (z i)}
  mul_mem' := fun ⟨F, a, b⟩ ⟨G, c, d⟩ => ⟨F.comp G, a.comp c, by simp [b, d]⟩
  add_mem' := fun ⟨F, a, b⟩ ⟨G, c, d⟩ => ⟨F + G, a.add c, by simp [b, d, Pi.add_def]⟩
  algebraMap_mem' a := ⟨_, .ofMatrix (a • 1 : Matrix Unit Unit k), by simp [Pi.smul_def]⟩

theorem tame_comm : W.tame x v = W.tame v x := by ext; exact exists_congr fun _ => and_congr_left' ⟨.symm, .symm⟩

theorem ops_le_tame : (W.Neutral x ⊓ W.Fin v).ops k ≤ W.tame x v := fun _ ⟨F, a, b⟩ => ⟨F, .of_neutral a, b⟩

theorem exists_tame {ι : Type} [Fintype ι] {m : Matrix κ ι (Module.End k K.M)} (h : ∀ a i, m a i ∈ W.tame x v) :
    ∃ F : K.Map ι κ, W.Tame x v F ∧ ∀ z, F z = fun a => ∑ i, m a i (z i) := by
  classical
  have := Fintype.ofFinite κ
  choose F t e using h
  refine ⟨_, .sum .univ fun a => .sum .univ fun i => (Tame.ofMatrix (.of fun b _ => if b = a then 1 else 0)).comp ((t a i).comp (.ofMat (.pull fun _ => i))), fun z => ?_⟩
  ext; simp [e, act_apply]

theorem bil_prod {Y' : K.Sub κ} (h : (W.Fin x ⊓ W.Fin v) Y) (h' : (W.Fin x ⊓ W.Fin v) Y') :
    (W.form (Y.prod Y')).bil x v = (W.form Y).bil x v + (W.form Y').bil x v := by
  have e {x} (h : W.Fin x Y) (h' : W.Fin x Y') : W.form (Y.prod Y') x = W.form Y x + W.form Y' x := by
    rw [W.form_eq h, W.form_eq h', W.form_eq (Class.prod _ h h'), W.ht_prod h h']
  simp only [Form.bil_eq, e h.1 h'.1, e h.2 h'.2, e (W.fin_add h.1 h.2) (W.fin_add h'.1 h'.2)]; ring

theorem Tame.bil_split {W : FlatSheaf k U K} {g : K.Map κ ι} (h : W.Tame x v f) (h' : W.Tame x v g) (y : (W.Fin x ⊓ W.Fin v) Y)
    (m : ∀ z ∈ Y, g (f z) ∈ Y) (e : ∀ z ∈ Y, f (g (f z)) = f z) :
    (W.form Y).bil x v = (W.form (Y ⊓ f.ker)).bil x v + (W.form (f.image Y)).bil x v := by
  have t := ((Tame.ofMat (1 : Mat ι ι)).add ((Tame.ofMat (-1 : Mat ι ι)).comp (h'.comp h))).pair h
  rw [← W.bil_prod (Class.inf _ y (h.1.preimage (Class.bot _))) (h.1.image y), ← t.bil_image ((Tame.ofMat 1).copair h') y (by simp [funext_iff])]
  congr 4; ext z
  simp only [mem_image, mem_prod, mem_inf]
  refine ⟨?_, fun ⟨⟨a, b⟩, w, c, d⟩ => ⟨_, add_mem a (m w c), ?_⟩⟩
  · rintro ⟨z, a, rfl⟩
    simp [← sub_eq_add_neg, ← Pi.sub_def, e z a, sub_mem a (m z a)]; exact ⟨z, a, rfl⟩
  · have : f ((fun i => z (.inl i)) + g (f w)) = f w := by rw [map_add, e w c, mem_bot.1 (mem_preimage.1 b), zero_add]
    ext (i | i) <;> simp only [pair_apply, Lin.Map.add_apply, comp_apply, this] <;> simp [d]

end GaussianFoundations.Points.Construction.FlatSheaf
