import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.Swap
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SquareProperties

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent
variable {R R₂ : Type} [Sections R] [OpField R₂] {𝒮 𝒮' : ℝ × ℝ → AddSubgroup R₂} {B : Space₂ 𝒮}

theorem Space₂.Keeps.toRespects {φ : R₂ ≃+* R₂} (k : B.Keeps φ.toRingHom) : B.Respects ⊥ φ := ⟨Set.image_subset_iff.2 fun _ => k.mem, fun D a _ => by
  simpa [Space₂.excess, Gens.map] using k.excess_eq a (Set.empty_subset _) D⟩

theorem HasImage.fewer {Y : Space R} {x : R →ₒ R₂} (h : HasImage B Y x) (le : 𝒮' ≤ 𝒮) (mul : ∀ {D D' f f'}, f ∈ 𝒮' D → f' ∈ 𝒮' D' → f * f' ∈ 𝒮' (D + D'))
    (copy : ∀ (g : GaussianFoundations.Laurent.Sym) {D f}, f ∈ 𝒮' D → g • f ∈ 𝒮' D) (snd : ∀ {b s}, s ∈ sec R b → x s ∈ 𝒮' (0, b)) :
    HasImage (𝒮 := 𝒮') ⟨B.Λ, B.G, B.Amb, B.Γ, fun m => B.smul_mem (le _ m), B.finite⟩ Y x :=
  ⟨mul, copy, fun m => h.nonneg (le _ m), h.generate, h.empty, snd, h.swaps, fun p => (h.image p).imp fun _ k => ⟨k.1, fun 𝓓 𝓢 a b m =>
    (k.2 𝓓 𝓢 a b fun p k => (m p k).imp_right (le _ ·)).imp fun _ i => ⟨i.const, i.idem, i.one_mul, i.zero, i.mem, i.len⟩⟩⟩

end FormsAsCovers.Blur.Image

namespace FormsAsCovers.Blur.True.HodgeSquare
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Diagonal Image
open QuaternionForms hiding red ulim

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} (Q : HodgeSquare M)

theorem isSquare_flip : letI x := Q.x; letI : Consts M.X.F Q.F := ⟨Q.y⟩; IsSquare (Op (ground 𝓖).k.lin) x := by
  obtain ⟨φ, a, b⟩ := Q.swap
  have le (F : Type) [OpField F] [Consts F Q.F] (ψ : F →+* M.X.F) (h : ∀ s, φ (emb F Q.F s) = Q.x (ψ s)) (W : Set M.X.F) (fin : W.Finite) (Λ) (p : Λ > 0) :
      excess (Op (ground 𝓖).k.lin) Λ W ∅ ≤ excess F Λ (Q.x '' W) ∅ := (Q.isSquare.le W fin Λ p).trans <| by
    simpa [Set.image_image, b] using excess_image_le (Λ := Λ) ψ φ.toRingHom h (Q.x '' W) ∅
  have u := Q.isSquare.x_emb; have v := Q.isSquare.y_emb
  let _ : Consts M.X.F Q.F := ⟨Q.y⟩
  exact ⟨u, v, le M.X.F (.id _) a⟩

variable [NeZero (2 * frank n - 2)] {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {𝔎 H ℒ : Type} [Group 𝔎] [Group H] [Preorder ℒ] [OrderBot ℒ] (ι : H →* 𝔾)

set_option maxHeartbeats 800000

def translate : H × H →* RingAut Q.polarised.Lim :=
  letI := Q.polarised.action (𝔾 × 𝔾) (A := Q.acts)
  (MulSemiringAction.toRingAut (ℕ → 𝔾 × 𝔾) Q.polarised.Lim).comp ((Pi.constMonoidHom ℕ _).comp (ι.prodMap ι))

omit [NeZero (2 * frank n - 2)] in
theorem translate_eq (g s) : Q.translate ι g s = UltraPower.map late (Q.hom (ι g.1, ι g.2)) s :=
  Eq.trans (b := termwise (fun _ => Q.hom (ι g.1, ι g.2)) s) rfl (termwise_const (Q.hom (ι g.1, ι g.2)) s)

theorem keeps_translate (g) : (Q.square mem).space₂.Keeps (Q.translate ι g).toRingHom := by
  have auto (g) : IsAuto (Op (ground 𝓖).k.lin) (Q.hom g) := ⟨⟨.id _, Q.acts.const g⟩, (Q.hom g⁻¹).toRingHom, .id _, Q.acts.const _, fun s =>
    (Q.acts.mul ..).symm.trans (by rw [inv_mul_cancel, Q.acts.one])⟩
  have above (g : H × H) (_ : ℕ) := Q.acts.above (ι g.1, ι g.2) (auto _)
  have le (g) {κ : Type} [Fintype κ] (s : κ → Q.polarised.Lim) (t) : Rk (Q.tower.image (Q.translate ι g <| s ·) t) ⊥ ≤ Rk (Q.tower.image s t) ⊥ := by
    have := Tower.Rk_termwise (above g) s Empty.elim t 0
    simp only [Tower.image.eq_1 (ι := Empty), iSup_of_empty, one_smul, Rat.cast_one, one_pow, mul_one, div_self Q.tower.v_pos.ne', ENNReal.ofReal_one, one_mul] at this
    exact this
  refine ⟨fun m => ⟨Tower.termwise_mem (above g) (by rw [one_smul]; exact m.1), Set.mem_of_eq_of_mem (Q.translate_eq ..) ((Q.lifts_hom _).poly m.2)⟩,
    fun {κ _ f D} T _ => (le g f fun k => deg (T - D k)).antisymm ((le g⁻¹ (Q.translate ι g <| f ·) fun k => deg (T - D k)).trans_eq' ?_)⟩
  exact congrArg (fun f => Rk (Q.tower.image f _) ⊥) (funext fun k => by rw [map_inv]; exact (Q.translate ι g).symm_apply_apply _)

variable {𝓒 : Cells n 𝔎 ℒ} (incl : H →* 𝔎) (dense : ∀ g l, ∃ h, g⁻¹ * incl h ∈ 𝓒.cell l) (same : ∀ h, (𝓒.label (incl h)).1 = ι h)

def cellAction : 𝓒.Action (Q.square mem) H where
  incl := incl
  dense := dense
  act := Q.translate ι
  respects g := (Q.keeps_translate mem ι g).toRespects
  copy g c s := (Q.translate_eq ..).trans ((map_smul (UltraPower.map late (Q.hom _)) c s).trans (congrArg (c • ·) (Q.translate_eq ι g s).symm))
  nearly g _ _ _ _ f h sub := (congrArg _ (Q.translate_eq ι g f)).mpr (Pair.Nearly.act (P := Q.pair) h (by rw [same, same]; exact Q.lifts_hom (ι g.1, ι g.2)) sub)

variable (M) in
abbrev single : MulSemiringAction H M.X.Lim := .compHom _ ((Pi.constMonoidHom ℕ 𝔾).comp ι)

theorem isProduct {C} (p : 0 < C) : letI := single M ι; M.X.geometry.Uniform H C →
    (Q.cellAction mem ι incl dense same).IsProduct C M.X.geometry (UltraPower.map late Q.y) (UltraPower.map late Q.x) := fun hom => by
  let _ := single M ι
  obtain ⟨a, b⟩ := M.X.symmetric 𝔾 (A := M.acts)
  have sym : M.X.geometry.Symmetric H := ⟨fun _ => a.const _, fun _ => a.sec _, fun _ => a.len _⟩
  have strong : M.X.geometry.Strong H := ⟨b.kernel, fun _ => b.len _⟩
  have act (j : M.X.F →ₒ Q.F) (c : H × H) (g : H) (e : ∀ s, Q.hom (ι c.1, ι c.2) (j s) = j (M.acts.hom (ι g) s)) (s : M.X.Lim) :
      Q.translate ι c (UltraPower.map late j s) = UltraPower.map late j (g • s) := by
    obtain ⟨s, rfl⟩ := UltraPower.mk_surjective late s
    refine (Q.translate_eq ..).trans (Eq.trans ?_ (congrArg _ (M.X.smul_mk (fun _ => ι g) s).symm))
    simp only [UltraPower.map_mk, e]
  exact ⟨⟨sym, strong, (Q.cellAction mem ι incl dense same).copy, fun c => act _ c _ (Q.hom_x _)⟩,
    ⟨sym, strong, (Q.cellAction mem ι incl dense same).copy, fun c => act _ c _ (Q.hom_y _)⟩,
    (Q.isSquare.hasImage_prod (X := M.X)).fewer (𝒮' := (Q.square mem).sec) (fun _ => inf_le_left) (Q.square mem).mul_mem (Q.square mem).copy_mem (Q.mem_sec₁ mem · |>.2),
    (IsSquare.hasImage_swap (X := M.X) (x := Q.x) Q.isSquare Q.isSquare_flip).fewer (𝒮' := fun D => (Q.square mem).sec D.swap) (fun _ => inf_le_left) (Q.square mem).mul_mem
      (fun g => (Q.square mem).copy_mem g) (Q.mem_sec₁ mem · |>.1), hom, p, M.X.ample⟩

end FormsAsCovers.Blur.True.HodgeSquare
