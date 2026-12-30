import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Basic
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Basic

noncomputable section
namespace RankTwoForms.Points.Blocks
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset Equiv
variable {K K' : Lin} [Tensor K] [Tensor K'] {j k : ℕ} {g : Fin j → Perm Site} {S T : Set Site} {ε : ℝ}

structure Avoids (g : Fin j → Perm Site) (S T : Set Site) : Prop where
  pairwise : Pairwise fun a b => Disjoint (g a '' S) (g b '' S)
  off (a) : Disjoint T (g a '' S)

def powKer (g : Fin j → Perm Site) (A : K.Sub Unit) (s : Finset (Fin j) := univ) : K.Sub Unit := s.sup fun a => perm (g a) A

namespace Avoids
variable (h : Avoids g S T) {A B : K.Sub Unit} {s : Finset (Fin j)}
include h

theorem on (o : On S A) : On Tᶜ (powKer g A) := Class.finsetSup _ fun a _ => On.compl (On.image o _) (h.off a)

theorem on_compl (o : On S A) {a} (n : a ∉ s) : On (g a '' S)ᶜ (powKer g A s) :=
  Class.finsetSup _ fun _ m => On.compl (On.image o _) (h.pairwise (ne_of_mem_of_not_mem m n).symm)

theorem indep (a : On S A) (b : On S B) {c} (n : c ∉ s) : Indep (perm (g c) A) (powKer g B s) := ⟨_, On.image a _, h.on_compl b n⟩

theorem rk_eq (o : On S A) (r : rk A = 1 / 2) (s) : rk (powKer g A s) = 1 - 1 / 2 ^ #s := by
  induction s using Finset.cons_induction with
  | empty => simp [powKer]
  | cons a s n k => rw [powKer, sup_cons, ← powKer, (h.indep o o n).rk_sup, k]; simp [r, n]; ring

theorem dist_le (a : On S A) (b : On S B) (r : rk A = 1 / 2) (r' : rk B = 1 / 2) (s) : dist (powKer g A s) (powKer g B s) ≤ 2 * #s / 2 ^ #s * dist A B := by
  induction s using Finset.cons_induction with
  | empty => simp [powKer]
  | cons c s n k =>
    have x := dist_sup_pow (h.indep a a n) (h.indep b a n)
    have y := dist_sup_pow (h.indep b a n).symm (h.indep b b n).symm
    simp only [pow_unit, sup_comm _ (perm (g c) B)] at x y
    simp only [powKer, sup_cons]
    refine (dist_triangle ..).trans ((add_le_add x.le y.le).trans ?_)
    simp [h.rk_eq a r, r', n]; grw [k]; apply le_of_eq; ring

theorem point (x : Galois.Point K K') (o : On S A) : x (powKer g A) = powKer g (x A) := by
  rw [powKer, x.map_finsetSup fun a b n => ⟨_, On.image o _, On.compl (On.image o _) (h.pairwise n)⟩]; simp [powKer]

theorem sampledSystem_top_pow {P : Type} {A : P → K.Sub Unit} [HasLim A] (o : ∀ z, On S (A z)) (s) : sampledSystem₂ ⊤ A ^ #s = sampledSystem₂ ⊤ fun z => powKer g (A z) s := by
  have lim t : HasLim fun z => powKer g (A z) t := by unfold powKer; infer_instance
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s n k =>
    rw [card_cons, pow_succ', k, ← sampled_perm (g a) ⊤ A, sampledSystem_mul (by simp) (fun z => On.image (o z) _) (by simp) fun z => h.on_compl (o z) n]; simp [powKer]

end Avoids

def jetRank (P : K.Sub Unit) (Z A : Fin k → K.Sub Unit) : ℝ := exc P (univ.inf fun c => Z c ⊔ A c)

def jetSum (P : K.Sub Unit) (Z A : Fin k → K.Sub Unit) : K.Sub (Unit ⊕ Fin k × Unit) := P.prod (.pi fun c => Z c ⊔ A c)

variable (k) in
def jetMat : Mat (Unit ⊕ Fin k × Unit) (Fin k × Unit) := (Mat.pull Prod.snd).comp .fst + .snd

variable {P : K.Sub Unit} {Z Z' A A' : Fin k → K.Sub Unit}

theorem rk_jetSum : rk ((jetSum P Z A).map (jetMat k)) = jetRank P Z A + ∑ c, rk (Z c ⊔ A c) := by
  have a := rk_exact (.pull (Prod.snd (α := Fin k))) P
  have b := rk_exact (.pull (Prod.snd (α := Fin k))) (P ⊓ (Lin.Sub.pi fun c => Z c ⊔ A c).comap (.pull Prod.snd))
  rw [inf_assoc, inf_of_le_right (b := ker _) (comap_mono _ bot_le), map_inf_comap,
    show (Lin.Sub.pi fun c => Z c ⊔ A c).comap (.pull Prod.snd) = univ.inf fun c => Z c ⊔ A c by ext; simp] at b
  rw [jetSum, jetMat, map_prod_comp_add, ← rk_pi, jetRank, exc]
  linarith [rk_sup_add_inf P (univ.inf fun c => Z c ⊔ A c), rk_sup_add_inf (P.map (.pull Prod.snd)) (.pi fun c => Z c ⊔ A c)]

theorem jetRank_perm (t : T.Countable) (p : On T P) (z : ∀ c, On T (Z c)) {g} (a : ∀ c, On Tᶜ (A c)) (b : ∀ c, On Tᶜ (perm g (A c))) :
    jetRank P Z (fun c => perm g (A c)) = jetRank P Z A := by
  obtain ⟨S, l, s, o⟩ := On.exists_countable_family fun c => On.inter (a c) (on_perm.1 (b c))
  obtain ⟨f, x, y⟩ := Site.exists_glue₂ t s 1 g (Set.disjoint_right.2 fun _ m => (l m).1) (by simpa [Set.disjoint_right, -Set.mem_image_equiv] using fun _ m => (l m).2)
  rw [eq_comm, jetRank, ← (perm f).excess_hom_eq]
  simp [jetRank, On.fixed p x, On.fixed (z _) x, On.congr (o _) y]

structure Data (S T : Set Site) (ε : ℝ) (Z A : Fin k → K.Sub Unit) : Prop where
  zeros (c) : On T (Z c)
  order (c) : rk (Z c) = 1 - ε
  on (c) : On S (A c)
  half (c) : rk (A c) = 1 / 2

theorem Data.map (d : Data S T ε Z A) (x : Galois.Point K K') : Data S T ε (fun c => x (Z c)) fun c => x (A c) :=
  ⟨fun c => x.on (d.zeros c), by simpa using d.order, fun c => x.on (d.on c), by simpa using d.half⟩

theorem Data.ulim {I : Type} (𝒰 : Ultrafilter I) {Z A : I → Fin k → K.Sub Unit} (d : ∀ i, Data S T ε (Z i) (A i)) [∀ c, HasLim (Z · c)] [∀ c, HasLim (A · c)] :
    Data S T ε (fun c => ulim 𝒰 (Z · c)) fun c => ulim 𝒰 (A · c) :=
  ⟨fun c => on_ultralimit (.of_forall fun i => (d i).zeros c), fun _ => tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp [(d _).order]),
    fun c => on_ultralimit (.of_forall fun i => (d i).on c), fun _ => tendsto_nhds_unique (tendsto_rk_ultralimit ..) (by simp [(d _).half])⟩

namespace Data
variable (d : Data S T ε Z A) (h : Avoids g S T)
include d h

theorem rk_eq (P) : rk ((jetSum P Z fun c => powKer g (A c)).map (jetMat k)) = (jetRank P Z fun c => powKer g (A c)) + k * (1 - ε / 2 ^ j) := by
  simp only [rk_jetSum, fun c => Indep.rk_sup ⟨_, d.zeros c, h.on (d.on c)⟩, d.order, h.rk_eq (d.on _) (d.half _)]; simp; ring

theorem point (x : Galois.Point K K') (P) : x (jetSum P Z fun c => powKer g (A c)) = jetSum (x P) (fun c => x (Z c)) fun c => powKer g (x (A c)) := by
  simp [jetSum, fun c => x.map_sup_of_indep ⟨_, d.zeros c, h.on (d.on c)⟩, h.point x (d.on _)]

theorem le_add (e : 0 ≤ ε) (o : ∀ c, On S (A' c)) (r : ∀ c, rk (A' c) = 1 / 2) {P'} (l : P ≤ P') (Z') : (jetRank P Z fun c => powKer g (A c)) ≤
    (jetRank P' Z' fun c => powKer g (A' c)) + ∑ c, (ε * (2 * j / 2 ^ j * dist (A c) (A' c)) + dist (Z c) (Z' c)) := by
  refine (excess_triangle₄ _ (univ.inf fun c => Z' c ⊔ powKer g (A' c)) _).trans (add_le_add (by unfold jetRank; gcongr) ?_)
  grw [excess_le_dist₂, dist_comm, dist_finsetInf]; gcongr with c
  refine (dist_triangle _ (Z c ⊔ powKer g (A' c)) _).trans (add_le_add ?_ (by simpa using dist_sup_sup (Z c) (powKer g (A' c)) (Z' c) (powKer g (A' c))))
  have := dist_sup_pow (Indep.symm ⟨_, d.zeros c, h.on (d.on c)⟩) (Indep.symm ⟨_, d.zeros c, h.on (o c)⟩)
  simp only [pow_unit, sup_comm _ (Z c)] at this
  rw [this, d.order, sub_sub_cancel, mul_comm]; gcongr; simpa using h.dist_le (d.on c) (o c) (d.half c) (r c) univ

end Data
end RankTwoForms.Points.Blocks
