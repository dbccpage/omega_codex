import Gln.GaussianModel.Foundations.Moduli.Germ.LeadingTerms
import Gln.GaussianModel.Foundations.Moduli.Germ.Tree.Main

noncomputable section
namespace GaussianFoundations.Moduli.Germ
open Filter Topology Set Rules GaussianFoundations.Flow

theorem Limit.exists_quotient {I : Type} {𝒰 : Ultrafilter I} {γ : I → Type} [∀ n, Lattice (γ n)] [∀ n, BoundedOrder (γ n)] [∀ n, RankLattice (γ n)]
    {K K' : ∀ n, γ n} {α β : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
    (Λ : Limit 𝒰 K α) (Λ' : Limit 𝒰 K' β) (l : ∀ n, K n ≤ K' n) (p : latticeCorank (Λ.lim K') ≠ 0) :
    ∃ q : α → β, (∀ X, q (Λ.lim X) = Λ'.lim X) ∧ q.Surjective ∧ ∀ X Y, exc (q X) (q Y) = exc X (Y ⊔ Λ.lim K') / latticeCorank (Λ.lim K') := by
  have t := Λ.tendsto (fun _ => ⊤) K'; rw [Λ.lim_top, excess_of_ge₂ le_top, Λ.rk_top] at t
  have H X Y : exc (Λ'.lim X) (Λ'.lim Y) = exc (Λ.lim X) (Λ.lim Y ⊔ Λ.lim K') / latticeCorank (Λ.lim K') :=
    Λ.lim_sup .. ▸ tendsto_nhds_unique (Λ'.tendsto X Y) (((Λ.tendsto ..).div t p).congr fun n => by
      simp [sup_assoc, l n, div_div_div_cancel_right₀ (Λ.pos n).ne'])
  choose f e using Λ.surjective
  have E X : Λ'.lim (f (Λ.lim X)) = Λ'.lim X := by apply le_antisymm <;> rw [← excess_eq_zero₂, H, e] <;> simp
  exact ⟨fun X => Λ'.lim (f X), E, Λ'.surjective.forall.2 fun X => ⟨_, E X⟩, fun X Y => by rw [H, e, e]⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} [Regularity c]

namespace Germs
variable {ℓ R b o o' : ℝ} {I : Type} {𝒰 : Ultrafilter I} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {g : Germs c ℓ 𝒰 Ω} {i j k : Fin 4} {ψ ψ' P B : line → ℝ}
  {α : Type} [Lattice α] [BoundedOrder α] [RankLattice α] [CompleteSpace α] (Λ : Limit 𝒰 (g.floor fun _ => R) α) (p : 0 < R)
include p

section
variable (ne : i ≠ j) (A : Admissible c ℓ (g.z i) (g.z j) o ψ) (b₀ : 0 ≤ b)
include ne A b₀

theorem sq_mul_corank_lim_D_sup (l : b + o ≤ R) : R ^ 2 * latticeCorank (Λ.lim (g.D i j ψ) ⊔ Λ.lim (g.x j b)) = o * b := by
  simpa using (leads Λ p ne A).sq_mul_latticeCorank_eq b₀ (by linarith)

theorem D_congr (A' : Admissible c ℓ (g.z i) (g.z j) o ψ') (l : b + o ≤ R) : Λ.lim (g.D i j ψ) ≤ Λ.lim (g.D i j ψ') ⊔ Λ.lim (g.x j b) := by
  have S := A.sup A'
  have e := mul_left_cancel₀ (pow_pos p 2).ne' ((sq_mul_corank_lim_D_sup Λ p ne A b₀ l).trans (sq_mul_corank_lim_D_sup Λ p ne S b₀ l).symm)
  have := eq_of_le_of_rk_le (sup_le_sup_right (Λ.mono (g.D_anti A.profile S.profile le_sup_left)) _) (sub_right_inj.1 e).le
  have := Λ.mono (g.D_anti (i := i) (j := j) A'.profile S.profile le_sup_right)
  order

theorem meet (kj : k ≠ j) (ik : i ≠ k) (A' : Admissible c ℓ (g.z k) (g.z j) o' ψ') (fP : c.square.Fin P) (fB : c.square.Fin B)
    (fits : Fits c.square.box ψ P (line.adj B)) (l : b + o + o' ≤ R) :
    let r := R ^ 3 * latticeCorank (Λ.lim (g.D i j ψ) ⊔ Λ.lim (g.D k j ψ') ⊔ Λ.lim (g.x j b))
    o * o' * b ≤ r ∧ (r ≤ o * o' * b → (Λ.lim (g.D i j ψ) ⊔ Λ.lim (g.x j b)) ⊓ (Λ.lim (g.D k j ψ') ⊔ Λ.lim (g.x j b)) ≤
      Λ.lim (g.D i k P) ⊔ Λ.lim (g.D k j (ψ' + B)) ⊔ Λ.lim (g.x j b)) := by
  have := A.nonneg; have := A'.nonneg
  have t := three Λ p ne A kj ik A' fP fB fits b₀ (by linarith)
  have e := sq_mul_corank_lim_D_sup Λ p ne A b₀ (by linarith); have e' := sq_mul_corank_lim_D_sup Λ p kj A' b₀ (by linarith)
  have y := (isSquare Λ p ne).rk_y ⟨b₀, by linarith⟩
  generalize Λ.lim (g.D i j ψ) = U, Λ.lim (g.D k j ψ') = U', Λ.lim (g.x j b) = Y, Λ.lim (g.D i k P) ⊔ Λ.lim (g.D k j (ψ' + B)) = T at *
  rw [max_eq_left (by linarith), max_eq_left (by linarith), exc] at t
  have m := rk_sup_add_inf (U ⊔ Y) (U' ⊔ Y); rw [← sup_sup_distrib_right] at m
  have le : U ⊓ U' ⊓ T ⊔ Y ≤ (U ⊔ Y) ⊓ (U' ⊔ Y) := by order
  unfold latticeCorank at *
  refine ⟨by linear_combination t + R ^ 3 * (rk_mono le + m) - R * (e + e' + y), fun h => ?_⟩
  rw [← eq_of_le_of_rk_le le (le_of_mul_le_mul_left (by linear_combination t + h + R ^ 3 * m - R * (e + e' + y)) (pow_pos p 3))]
  order

end

theorem isCube {χ : Fin 4 → Fin 4 → line → ℝ} (adm : ∀ {i j}, i ≠ j → Admissible c ℓ (g.z i) (g.z j) 1 (χ i j))
    (symm : ∀ {i j}, i ≠ j → line.adj (χ i j) = χ j i) :
    IsCube R (Lies Λ) (fun i a => Λ.lim (g.x i a)) fun i j a => Λ.lim (g.D i j (max a 0 • χ i j)) := by
  have A' {i j} (ne : i ≠ j) (a : ℝ) := (adm ne).smul (le_max_right a 0)
  have A {i j} (ne : i ≠ j) {a : ℝ} (q : 0 ≤ a) : Admissible c ℓ (g.z i) (g.z j) a (max a 0 • χ i j) := by simpa [q] using A' ne a
  have X i {a} (q : 0 ≤ a) (l : a ≤ R) : latticeCorank (Λ.lim (g.x i a)) = a / R := by simp [latticeCorank, rk_lim_x Λ p i ⟨q, l⟩]
  have U {i j b a} (ne : i ≠ j) (b₀ : 0 ≤ b) (q : 0 ≤ a) (l : b + a ≤ R) :
      latticeCorank (Λ.lim (g.D i j (max a 0 • χ i j)) ⊔ Λ.lim (g.x j b)) = a * b / R ^ 2 := by rw [← sq_mul_corank_lim_D_sup Λ p ne (A ne q) b₀ l]; field_simp
  have below {i j} (ne : i ≠ j) : Below R (fun a => Λ.lim (g.x i a)) (fun a => Λ.lim (g.D i j (max a 0 • χ i j))) fun a => Λ.lim (g.x j a) :=
    fun _ _ _ _ _ _ q q' e l => by simpa using (leads Λ p ne (A ne q)).x_below q' e l
  refine ⟨isLegs Λ p, fun i a => lies_lim Λ (g.on_x (mem_singleton i) a), fun i _ _ l => Λ.mono fun n => g.x_anti i n l, X, fun i j => ?_,
    fun _ _ => lies_lim Λ (g.on_D (by simp) (by simp)),
    fun ne a b l => Λ.mono (g.D_anti (A' ne a).profile (A' ne b).profile (smul_le_smul_of_nonneg_right (by gcongr) (adm ne).profile.1)), U,
    fun ne _ _ _ _ q q' _ _ e l => by simpa using (leads Λ p ne (A ne q)).u_below q' e l, below,
    fun {i j a b o} ne a₀ b₀ q l => ?_, fun ne kj ik b₀ q q' l => (div_le_iff₀' (pow_pos p 3)).2
      (meet Λ p ne (A ne q) b₀ kj ik (A kj q') .zero .zero (by simp [Fits]) l).1, fun {i j k b o o' a a'} ne kj ik b₀ q q' a₀ a₁ e l => ?_⟩
  · obtain rfl | ne := eq_or_ne i j
    · rfl
    ext a; congr 1; funext n; rw [D, D, Factor.symm (g.disjoint n ne) (A' ne a).fin.1, adj_smul, symm ne]
  · have s := sq_mul_corank_lim_D_sup Λ p ne.symm (A ne q).adj a₀ (by linarith)
    rw [show g.D j i (line.adj (max o 0 • χ i j)) = g.E i j (max o 0 • χ i j) 0 0 from
      funext fun n => by rw [E_zero, D, D, Factor.symm (g.disjoint n ne) (A ne q).fin.1]] at s
    rw [le_div_iff₀' (pow_pos p 2)]; simpa using (leads Λ p ne (A ne q)).orders ⟨a₀, by linarith⟩ ⟨b₀, by linarith⟩ s.le
  have anti {a b} (l : a ≤ b) := Λ.mono (g.D_anti (i := k) (j := j) (A' kj a).profile (A' kj b).profile (smul_le_smul_of_nonneg_right (by gcongr) (adm kj).profile.1))
  obtain le | lt := le_or_gt a' o'
  · exact inf_le_of_right_le (le_sup_of_le_right (sup_le_sup_right (anti le) _))
  refine excess_eq_zero₂.1 (le_antisymm (ge_of_tendsto ((Continuous.tendsto' (f := fun t => a' * b / R ^ 2 - t * b / R ^ 2) (by fun_prop) a' 0 (sub_self _)).mono_left
    nhdsWithin_le_nhds) (mem_of_superset (Ioo_mem_nhdsLT lt) fun t ⟨t₀, t₁⟩ => ?_)) (exc_nonneg ..))
  obtain ⟨P, B, aP, aB, fits⟩ := (A ne q).exists_split (g.z k) g.pos a₀ (sub_pos.2 t₀).le (by linarith)
  have m := (meet Λ p ne (A ne q) b₀ kj ik (A kj q') aP.fin aB.fin fits l).2 <| by
    grw [sup_assoc, Tree.corank_le_of_below (S := {i}) (isLegs Λ p) (fun a => lies_lim Λ (g.on_x (mem_singleton i) a))
      (fun a => lies_lim Λ (g.on_x (S := {i}ᶜ) ne.symm a)) (isSquare Λ p ne).anti_y (isSquare Λ p ne).y_zero (@X i) (below ne) b₀ q (by linarith)
      (lies_lim Λ (g.on_D (S := {i}ᶜ) ik.symm ne.symm)), U kj b₀ q' (by linarith)]
    apply le_of_eq; field_simp
  have h₁ := D_congr Λ p ik aP b₀ (A ik a₀) (by linarith)
  have h₂ := D_congr Λ p kj (add_sub_cancel o' t ▸ (A kj q').add aB) b₀ (A kj (q'.trans t₀.le)) (by linarith)
  rw [mem_ofPred_eq, ← U kj b₀ a₁ (by linarith), ← U kj b₀ (q'.trans t₀.le) (by linarith), latticeCorank, latticeCorank, sub_sub_sub_cancel_left,
    ← excess_of_ge₂ (sup_le_sup_right (anti t₁.le) _)]
  exact (excess_mono₃ (by order) (sup_comm ..).le).trans (excess_sup_right_le ..)

end Germs

instance : FormFamily c := by
  refine ⟨fun z₁ z₂ p => (exists_peak c z₁ z₂ p one_pos).imp fun _ h => h.1, fun {ℓ N I 𝒰 Ω _} g χ p adm => ?_⟩
  have := g.unbounded; have r : 0 < 8 * N := by positivity
  obtain ⟨α, _, _, _, _, ⟨Λ⟩⟩ := exists_limit 𝒰 _ (g.floor_lt fun _ => r)
  obtain ⟨β, _, _, _, _, ⟨Λ'⟩⟩ := exists_limit 𝒰 _ (g.floor_lt (Tree.side_pos p))
  have cube := Germs.isCube Λ r (χ := fun i j => if i < j then χ i j else line.adj (χ j i))
    (fun {i j} ne => by split_ifs with l; exacts [adm _ _ l, (adm j i (by order)).adj])
    fun ne => by obtain l | l := ne.lt_or_gt <;> simp [l, l.not_gt]
  have le i : side N i ≤ 8 * N := by linarith [Tree.side_le p i]
  have Z (S : Finset (Fin 4)) : (Λ.lim fun n => S.sup fun i => g.x i (side N i) n) = S.sup fun i => Λ.lim (g.x i (side N i)) := by
    induction S using Finset.cons_induction <;> simp only [Finset.sup_empty, Finset.sup_cons, Λ.lim_bot, Λ.lim_sup, *]
  have pos (S : Finset (Fin 4)) : 0 < latticeCorank (Λ.lim fun n => S.sup fun i => g.x i (side N i) n) := by
    induction S using Finset.cons_induction with
    | empty => simp [latticeCorank]
    | cons i S m ih =>
      simp only [Finset.sup_cons, Λ.lim_sup]; have := Tree.side_pos p i
      rw [Tree.latticeCorank_sup cube.1 (cube.on_x i _) (cube.mono (Germs.lies_lim Λ (g.on_sup S _)) (by simpa)), cube.corank_x_eq i this.le (le i)]; positivity
  obtain ⟨q, e, s, H⟩ := Λ.exists_quotient Λ' (fun n => Finset.sup_mono_fun fun i _ => g.x_anti i n (le i)) (pos .univ).ne'
  obtain ⟨lies, F⟩ := Trees.out q p cube (Z .univ) s H
  refine ⟨β, _, _, _, inferInstance, Λ', lies, _, F, by simp [e], fun i j a l => ?_⟩
  rw [ite_eq_right l.ne', congrFun (cube.symm i j) a, e, ite_eq_left l]

end GaussianFoundations.Moduli.Germ
