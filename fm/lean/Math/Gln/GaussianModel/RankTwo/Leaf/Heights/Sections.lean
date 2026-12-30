import Gln.GaussianModel.RankTwo.Leaf.Heights.TwoVariablePolynomials
import Gln.GaussianModel.RankTwo.Leaf.Heights.DirectImageRank
import Gln.GaussianModel.RankTwo.Leaf.Heights.GeneralConstants

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {F : Lin} [Tensor F] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X Y : Qbar → F.Sub ι} {V V' t ε : ℝ} {n n' : ℕ} {x : Qbar}
  {s s' : Finset Qbar}

omit [Tensor F] in
theorem left_swap (X : F.Sub ι) : (X.left κ).reindex (.prodComm ..) = X.right κ := by ext; simp

omit [Tensor F] in
theorem right_swap (X : F.Sub ι) : (X.right κ).reindex (.prodComm ..) = X.left κ := by ext; simp

theorem finsetInf_sup_pow {α : Type} {X : α → F.Sub ι} {Q S} (x : ∀ a, On S (X a)) (q : On Sᶜ Q) (s : Finset α) :
    (s.inf fun a => X a ⊔ .pow ι Q) = s.inf X ⊔ .pow ι Q := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons y s _ ih => rw [inf_cons, inf_cons, ih, inf_sup_pow (On.indep_compl (x _) q) (On.indep_compl (Class.finsetInf _ fun _ _ => x _) q)]

namespace Polys
open Polynomial
variable (P : Polys τ F)

theorem kernel_eq_rem (p : 0 ≤ ε) : P.kernel (Fin n) n x ε = (P.rem _ ((Width.N τ).root x ε)).ker := by
  rw [P.kernel_eq (.adm _) p, Acts.multiples, P.polys_eq_top (by simp), top_inf_eq]

theorem ker_sup_right (p : 0 ≤ ε) {Y : F.Sub ι} (o : On P.sitesᶜ Y) :
    (P.rem κ ((Width.N τ).root x ε)).ker.left ι ⊔ Y.right κ = ((P.rem κ ((Width.N τ).root x ε)).left ι).preimage (Y.right κ) := by
  have q := IsMonic.root (Q := .N τ) (.adm x) p
  rw [← Lin.Map.preimage_left, left_bot]
  refine le_antisymm (sup_le (by gcongr; simp) fun y m => Lin.Map.mem_preimage.2 (P.oper_mem_right q.rem (P.stable o) m)) fun y m =>
    Lin.Sub.mem_sup.2 ⟨_, ?_, _, Lin.Map.mem_preimage.1 m, sub_add_cancel ..⟩
  rw [Lin.Map.mem_preimage, map_sub]
  simp [P.rem_rem q q (by simp)]

theorem exists_mul (p : 0 ≤ ε) (p' : 0 ≤ t) (z : 0 ≤ V) (l : V + t ≤ Nat.card μ) (x) : ∃ f : F.Map κ μ,
    f.image (P.polys κ V) ≤ P.polys μ (V + t) ⊓ (P.rem μ ((Width.N τ).root x t)).ker ∧ ∀ y ≠ x, ∃ U, IsOper Adm U ∧
      ∀ a ∈ P.polys κ V, P.oper μ κ U (P.rem μ ((Width.N τ).root y ε) (f a)) = P.rem κ ((Width.N τ).root y ε) a := by
  have q := IsMonic.root (Q := .N τ) (.adm x) p'
  have r := (Width.N τ).ratio_len z
  have comp {ι : Type} [Finite ι] {T} (h : IsOper Adm T) {a} (m : a ∈ P.polys κ V) :=
    P.oper_oper_on (κ'' := ι) h (.mul q.poly) m r (Width.ratio_add _ r q.ratio) (.of_forall fun _ _ => Acts.degree_mul_lt_add le_rfl) l
  refine ⟨P.oper κ μ fun i p => (Width.N τ).root x t i * p, Lin.Map.image_le_iff.2 fun a m => Lin.Map.mem_preimage.2
    ⟨P.oper_mem_polys (.mul q.poly) m r (Width.ratio_add _ r q.ratio) (.of_forall fun _ _ => Acts.degree_mul_lt_add le_rfl), ?_⟩, fun y n => ?_⟩
  · simp [Acts.rem, comp q.rem m, self_mul_modByMonic (q.monic _)]
  have q' := IsMonic.root (Q := .N τ) (.adm y) p
  obtain ⟨u, v, -, h, e⟩ := Bezout.root (Q := .N τ) (s := ε) (t := t) (.adm y) (.adm x) (distinct_adm.2 n)
  refine ⟨_, q'.rem.comp (.mul h), fun a m => ?_⟩
  rw [P.oper_rem (q'.rem.comp (.mul h)) q', comp ((q'.rem.comp (.mul h)).comp q'.rem) m]
  refine P.oper_ext fun i p => modByMonic_eq_of_dvd_sub (q'.monic i) ⟨-u i * p - v i * ((Width.N τ).root x t i * p /ₘ (Width.N τ).root y ε i), ?_⟩
  rw [modByMonic_eq_sub_mul_div]; linear_combination p * e i

end Polys

namespace Line
variable (𝒜 : Line τ F)

def sections (n : ℕ) (ε : ℝ) (s : Finset Qbar) (X : Qbar → F.Sub ι) : F.Sub (Fin n × ι) := s.inf fun x => (𝒜.zeros n x ε).left ι ⊔ (X x).right _

def dim (V ε : ℝ) (s : Finset Qbar) (X : Qbar → F.Sub ι) : ℝ := rk ((𝒜.polys ⌈V⌉₊ V).left ι ⊓ 𝒜.sections ⌈V⌉₊ ε s X)

theorem sections_unit (X : Qbar → F.Sub Unit) : 𝒜.sections n ε s X = (𝒜.relations n ε s X).left Unit := by
  simp only [relations, left_finsetInf, left_sup, sections]
  congr! 3; ext; simp [Unique.forall_iff]

@[gcongr] theorem sections_mono (l : ∀ x, X x ≤ Y x) : 𝒜.sections n ε s X ≤ 𝒜.sections n ε s Y := inf_mono_fun fun x _ => by gcongr; exact l x

theorem dim_anti (l : s ⊆ s') : 𝒜.dim V ε s' X ≤ 𝒜.dim V ε s X := rk_mono (inf_le_inf_left _ (inf_mono l))

theorem dim_perm {g : Equiv.Perm Site} (f : ∀ s ∈ 𝒜.sites, g s = s) : 𝒜.dim V ε s (fun x => perm g (X x)) = 𝒜.dim V ε s X := by
  refine .trans ?_ ((perm g).rk_eq _)
  simp [dim, sections, -Emb.rk_eq, On.fixed (𝒜.on_polys ..) f, On.fixed (𝒜.on_zeros ..) f]

variable (o : ∀ x, On 𝒜.sitesᶜ (X x)) (o' : ∀ x, On 𝒜.sitesᶜ (Y x))
include o

theorem excess_sections_le₃ (p : 0 ≤ ε) (p' : 0 ≤ t) (z : 0 ≤ V) (l : V + t ≤ n') (m : x ∉ s) :
    exc ((𝒜.polys n V).left ι) (𝒜.sections n ε s X) ≤ exc ((𝒜.polys n' (V + t) ⊓ 𝒜.zeros n' x t).left ι) (𝒜.sections n' ε s X) := by
  obtain ⟨_, _, _, _, e, P, h⟩ := 𝒜.model
  obtain ⟨f, im, inv⟩ := P.exists_mul (κ := Fin n) (μ := Fin n') p p' z (by simpa) x
  replace o y : On P.sitesᶜ (e (X y)) := h.sites ▸ e.on (o y)
  rw [← e.excess_hom_eq, ← e.excess_hom_eq]
  simp only [sections, Hom.map_finsetInf, Hom.map_sup, Hom.map_inf, Lax.map_left, Lax.map_right, h.zeros, h.polys, P.kernel_eq_rem, p, p', P.ker_sup_right p (o _)]
  refine le_trans ?_ (excess_mono₃ (left_mono im) le_rfl)
  rw [← Lin.Map.image_left]
  refine le_trans ?_ ((excess_mono₃ ((f.left ι).gc.le_u_l _) le_rfl).trans ((f.left ι).excess_preimage_le₄ ..))
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
  refine sub_le_sub_left (rk_mono fun a k => ⟨k.1, mem_finsetInf.2 fun y m' => ?_⟩) _
  obtain ⟨U, u, inv⟩ := inv y (ne_of_mem_of_not_mem m' m)
  simp only [Lin.Sub.mem_inf, Lin.Map.mem_preimage, mem_finsetInf] at k
  simpa [inv _ (mem_left.1 k.1 _)] using P.oper_mem_right (κ' := Fin n) u (P.stable (o y)) (k.2 y m')

theorem dim_eq (p : 0 ≤ ε) (z : 0 ≤ V) (l : V ≤ n) : 𝒜.dim V ε s X = rk ((𝒜.polys n V).left ι ⊓ 𝒜.sections n ε s X) := by
  have {n n' : ℕ} (l : V ≤ n) (l' : V ≤ n') : rk ((𝒜.polys n' V).left ι ⊓ 𝒜.sections n' ε s X) ≤ rk ((𝒜.polys n V).left ι ⊓ 𝒜.sections n ε s X) := by
    have := (𝒜.excess_sections_le₃ o (n := n) (n' := n') p le_rfl z (by simpa) s.exists_notMem.choose_spec).trans (excess_mono₃ (left_mono inf_le_left) le_rfl)
    simpa only [excess_eq_rank_sub_rank_inf₂, add_zero, rk_left, 𝒜.rk_polys z, l, l', sub_le_sub_iff_left] using this
  exact (this l (Nat.le_ceil _)).antisymm (this (Nat.le_ceil _) l)

include o' in
theorem excess_zeros_left_sup_right_eq_mul (p : 0 ≤ ε) (l : ε ≤ n) :
    exc ((𝒜.zeros n x ε).left ι ⊔ (X x).right _) ((𝒜.zeros n x ε).left ι ⊔ (Y x).right _) = ε * exc (X x) (Y x) := by
  have := excess_tensor₂ (Class.top _) (𝒜.on_zeros n x ε) (o x) (o' x)
  rw [exc, ← sup_sup_distrib_left, sup_left_comm, ← exc]
  simpa [Lin.Sub.tens, excess_of_ge₂ le_top, 𝒜.rk_zeros p l] using this

include o' in
theorem dim_le_add (p : 0 ≤ ε) (l : ε ≤ V) : 𝒜.dim V ε s X ≤ 𝒜.dim V ε s Y + ∑ x ∈ s, ε * exc (X x) (Y x) := by
  refine (rk_le_rk_add_excess ..).trans (add_le_add le_rfl ((excess_inf_inf ..).trans ?_))
  rw [excess_self₃, zero_add]
  exact (excess_finsetInf_le_sum₅ ..).trans (sum_le_sum fun x m => (excess_mono₃ (inf_le m) le_rfl).trans (𝒜.excess_zeros_left_sup_right_eq_mul o o' p (l.trans (Nat.le_ceil _))).le)

theorem dim_cons (p : 0 ≤ ε) (z : 0 ≤ V) (m : x ∉ s) : 𝒜.dim (V + ε) ε (cons x s m) X ≤ 𝒜.dim V ε s X + ε * rk (X x) := by
  obtain ⟨n, l⟩ := exists_nat_ge (V + ε)
  have e := excess_inf_eq_add ((𝒜.polys n (V + ε)).left ι) ((𝒜.zeros n x ε).left ι ⊔ (X x).right _) (𝒜.sections n ε s X)
  have a := (𝒜.excess_sections_le₃ o (n := n) p p z l m).trans (excess_mono₃ ((left_inf ..).trans_le (inf_le_inf_left _ (le_sup_left (b := (X x).right (Fin n))))) le_rfl)
  have b := excess_tensor₂ (𝒜.on_polys n (V + ε)) (𝒜.on_zeros n x ε) (Class.top _) (o x)
  rw [Lin.Sub.tens, right_top, inf_top_eq, exc.eq_1 (𝒜.polys ..),
    ((𝒜.isCompl_zeros p (by linarith)).codisjoint.mono_right (𝒜.polys_mono (le_add_of_nonneg_left z))).symm.eq_top] at b
  rw [b, ← sub_eq_iff_eq_add'] at e
  rw [𝒜.dim_eq o p (by positivity) l, 𝒜.dim_eq o p z (n := n) (by linarith), sections, inf_cons, ← sections]
  rw [← e] at a
  simp only [excess_eq_rank_sub_rank_inf₂, rk_left, rk_top, top_inf_eq, Nat.card_fin] at a
  rw [𝒜.rk_polys, 𝒜.rk_polys, 𝒜.rk_zeros] at a <;> linarith

theorem dim_le_of_le (p : 0 ≤ ε) (z : 0 ≤ V) (l : V ≤ V') : 𝒜.dim V' ε s X ≤ 𝒜.dim V ε s X + Nat.card ι * (V' - V) := by
  have c := Nat.le_ceil V'
  rw [𝒜.dim_eq o p z (l.trans c)]
  refine (rk_le_rk_add_excess ..).trans (add_le_add le_rfl ((excess_inf_right_le ..).trans ?_))
  rw [excess_left₂, excess_of_ge₂ (𝒜.polys_mono l), 𝒜.rk_polys z (l.trans c), 𝒜.rk_polys (z.trans l) c]

include o' in
theorem sections_inf : (𝒜.sections n ε s fun x => X x ⊓ Y x) = 𝒜.sections n ε s X ⊓ 𝒜.sections n ε s Y := by
  refine .trans (inf_congr rfl fun x _ => ?_) inf_inf
  simpa [Lin.Sub.tens] using isProduct_tens.flip.layer_inf (b := ⊤) Indep.top_left (On.indep_compl (𝒜.on_zeros n x ε) (o x)) Indep.top_left
    (On.indep_compl (𝒜.on_zeros n x ε) (o' x)) le_top

include o' in
theorem dim_supermodular : 𝒜.dim V ε s X + 𝒜.dim V ε s Y ≤ (𝒜.dim V ε s fun x => X x ⊔ Y x) + 𝒜.dim V ε s fun x => X x ⊓ Y x := by
  unfold dim
  rw [← rk_sup_add_inf, 𝒜.sections_inf o o', ← inf_inf_distrib_left]
  gcongr; apply sup_le <;> gcongr <;> simp

theorem dim_exact (f : Mat ι κ) : 𝒜.dim V ε s X ≤ (𝒜.dim V ε s fun x => X x ⊓ ker f) + 𝒜.dim V ε s fun x => (X x).map f := by
  have l (C : F.Sub (Fin ⌈V⌉₊)) : (C.left ι).map (f.right _) ≤ C.left κ := by
    simpa [Lin.Sub.tens] using (tens_map (X := C) (Y := ⊤) Indep.top_right f).ge.trans inf_le_left
  unfold dim
  rw [← rk_exact (f.right _), 𝒜.sections_inf o fun _ => by in_class, inf_assoc]
  refine add_le_add ?_ (rk_mono (le_inf ((Lin.Sub.map_mono _ inf_le_left).trans (l _))
    (Finset.le_inf fun x m => (Lin.Sub.map_mono _ (inf_le_right.trans (inf_le m))).trans ?_)))
  · gcongr; exact Finset.le_inf fun x _ => le_sup_of_le_right (by rw [right_comap, right_bot])
  · rw [Lin.Sub.map_sup, right_map]; gcongr; exact l _

omit o in
theorem dim_sup_pow {S} {Q : F.Sub Unit} (z : 0 ≤ V) (x : ∀ x, On S (X x)) (q : On (𝒜.sites ∪ S)ᶜ Q) :
    (𝒜.dim V ε s fun x => X x ⊔ Q.pow ι) = V * (Nat.card ι * rk Q) + 𝒜.dim V ε s X * (1 - rk Q) := by
  have on y : On (𝒜.sites ∪ S) ((𝒜.zeros ⌈V⌉₊ y ε).left ι ⊔ (X y).right _) := Class.sup _ (Class.left _ (On.inl (𝒜.on_zeros ..))) (Class.right _ (On.inr (x y)))
  have e : (𝒜.sections ⌈V⌉₊ ε s fun x => X x ⊔ Q.pow ι) = 𝒜.sections _ ε s X ⊔ Q.pow _ := by
    simp only [sections, ← finsetInf_sup_pow on q, right_sup, pow_right, sup_assoc]
  have := excess_inf_pow_sup_pow (Y := 𝒜.sections _ ε s X) (Class.left _ (On.inl (𝒜.on_polys _ V))) (Class.finsetInf _ fun _ _ => on _) (Class.top _) q
  simp only [pow_top, inf_top_eq, excess_eq_rank_sub_rank_inf₂, top_inf_eq, rk_top, Nat.card_unique, rk_left, 𝒜.rk_polys z (Nat.le_ceil _), Nat.cast_one] at this
  rw [dim, dim, e]; linarith

omit o in
theorem dim_twist {g : Equiv.Perm Site} (d : Disjoint 𝒜.sites (g '' 𝒜.sites)) {v : ℕ} {X Y Y' : Qbar → F.Sub (Fin v)} {a c : Qbar} {δ w w' : ℝ} (a0 : a ≠ 0)
    (ox : ∀ x, On 𝒜.sitesᶜ (X x)) (oy : ∀ x, On 𝒜.sitesᶜ (Y x)) (oy' : ∀ x, On 𝒜.sitesᶜ (Y' x)) (hx : ∀ x, perm g (𝒜.zeros v (a * x + c) δ) ≤ X x)
    (hy : ∀ x, perm g (𝒜.polys v w) ≤ Y x) (hy' : ∀ x, perm g (𝒜.polys v w') ≤ Y' x) (p : 0 ≤ ε) (p' : 0 ≤ δ) (m : w ∈ Set.Icc δ v) (m' : w' ∈ Set.Icc δ v)
    (lo : v ≤ V) (hi : V + v ≤ n) (e : V' + w' = V + w + δ) :
    (𝒜.dim V' ε s fun x => X x ⊓ Y' x) + V * w ≤ (𝒜.dim V ε s fun x => X x ⊓ Y x) + 𝒜.dim V' ε s Y' + (v + n) * ε := by
  classical
  obtain ⟨_, _⟩ := m; obtain ⟨_, _⟩ := m'
  let C V w := (𝒜.polys n V).tens (perm g (𝒜.polys v w))
  have move : C V w ≤ C (V' + ε) (w' + ε) ⊔ 𝒜.sections n ε s X := by
    refine le_trans ?_ (sup_le_sup_left (𝒜.sections_mono hx) _)
    obtain ⟨_, _, _, _, j, P, h⟩ := 𝒜.model
    have t := P.twice_perm (h.sites ▸ d)
    have k x : perm g (j (𝒜.zeros v x δ)) = ((P.map (perm g).toHom).rem _ ((Width.N τ).root x δ)).ker := by
      rw [h.zeros, ← P.map_kernel, Acts.kernel_eq _ (.adm _) p', Acts.multiples, Acts.polys_eq_top _ (by simp), top_inf_eq]
    rw [← j.le_iff]
    simp only [C, sections, Lin.Sub.tens, Hom.map_finsetInf, Hom.map_sup, Hom.map_inf, Lax.map_left, Lax.map_right, j.map_perm, k]
    simp only [h.zeros, h.polys, P.kernel_eq_rem p, ← P.map_polys]
    obtain l | l := le_total (w' - δ) w
    · refine le_trans (by rw [add_sub_cancel]; rfl) ((t.tens_le (V := V) (b := w' - δ) a c (by linarith) (by linarith) (sub_nonneg.2 l) p p'
        (by rw [Nat.card_fin]; linarith) s).trans (sup_le_sup_right ?_ _))
      exact inf_le_inf (left_mono (P.polys_mono (by linarith))) (right_mono (Acts.polys_mono _ (by linarith)))
    · have := reindex_mono (e := .prodComm ..) (t.symm.tens_le (κ := Fin v) (μ := Fin n) (V := w) (b := V - (w' - w)) (r := w' - w) a⁻¹ (-c / a) (by linarith)
        (by linarith) (by linarith) p' p (by simpa) (s.image (a * · + c)))
      refine le_trans (fun y m => ?_) (this.trans ((reindex_sup ..).trans_le (sup_le_sup (fun y m => ?_) (Finset.le_inf fun x m => ?_))))
      · simpa [and_comm] using m
      · rw [Lin.Sub.tens, reindex_inf, left_swap, right_swap] at m
        exact ⟨left_mono (P.polys_mono (by linarith)) m.2, right_mono (Acts.polys_mono _ (by linarith)) m.1⟩
      · refine (reindex_mono (inf_le (mem_image_of_mem _ m))).trans ?_
        rw [reindex_sup, left_swap, right_swap, sup_comm, show a⁻¹ * (a * x + c) + -c / a = x by field_simp; ring]
  have near {n : ℕ} {t : ℝ} (z : 0 ≤ t) (l : t ≤ n) : exc (𝒜.polys n (t + ε)) (𝒜.polys n t) ≤ ε := by
    rw [excess_of_ge₂ (𝒜.polys_mono (by linarith)), 𝒜.rk_polys z l, sub_le_iff_le_add']
    exact (le_total (t + ε) n).elim (fun l => (𝒜.rk_polys (by linarith) l).le) (le_trans (by simpa using rk_le_card (𝒜.polys n _)))
  have e₁ : exc (C V w) (𝒜.sections n ε s X) ≤ v * ε + n * ε + exc ((𝒜.polys n V').left _ ⊓ 𝒜.sections n ε s Y') (𝒜.sections n ε s X) := by
    refine (excess_mono₃ move le_rfl).trans ((excess_sup_le₂ ..).trans ?_)
    rw [excess_self₃, add_zero]
    refine (excess_triangle₄ _ (C V' w') _).trans (add_le_add ((excess_inf_inf ..).trans ?_)
      (excess_mono₃ (inf_le_inf_left _ (Finset.le_inf fun x _ => le_sup_of_le_right (right_mono (hy' x)))) le_rfl))
    simp only [excess_left₂, excess_right₃, Emb.excess_hom_eq, Nat.card_fin]
    gcongr <;> apply near <;> linarith
  have e₂ : rk (C V w ⊓ 𝒜.sections n ε s X) ≤ rk ((𝒜.polys n V).left _ ⊓ 𝒜.sections n ε s Y ⊓ 𝒜.sections n ε s X) :=
    rk_mono (inf_le_inf_right _ (inf_le_inf_left _ (Finset.le_inf fun x _ => le_sup_of_le_right (right_mono (hy x)))))
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rk_tens (On.indep (𝒜.on_polys ..) (On.image (𝒜.on_polys ..) g) d), Emb.rk_eq, 𝒜.rk_polys, 𝒜.rk_polys] at e₁
  rw [𝒜.dim_eq (n := n) (fun x => Class.inf _ (ox x) (oy' x)), 𝒜.dim_eq (n := n) (fun x => Class.inf _ (ox x) (oy x)), 𝒜.dim_eq (n := n) oy',
    𝒜.sections_inf ox oy, 𝒜.sections_inf ox oy', inf_comm (𝒜.sections n ε s X), inf_comm (𝒜.sections n ε s X), ← inf_assoc, ← inf_assoc]
  all_goals linarith

end Line
end RankTwoForms.Leaf
