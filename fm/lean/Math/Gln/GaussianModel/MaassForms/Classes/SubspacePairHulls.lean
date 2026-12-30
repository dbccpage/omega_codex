import Gln.GaussianModel.MaassForms.Variety.Hull.Product
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.Complement

noncomputable section
namespace Maass.Pairs
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι κ : Type} [Finite ι] [Finite κ] {N A K : Ω.Sub ι} {N' A' : Ω.Sub κ} {Q : Ω.Sub Unit} {Λ : ℝ}

theorem hull_le_of_op (l : 0 ≤ Λ) (g : Ω.Sub ι → Ω.Sub κ) (c : ∀ K, k K → k (g K)) (e : ∀ X Y, exc (g X) (g Y) ≤ exc X Y) (n : N' ≤ g N) (a : g A ≤ A') :
    rawHull k Λ N' A' ≤ rawHull k Λ N A :=
  (unnormalisedHull_mono l le_rfl n a).trans <| le_rawHull fun K h => (rawHull_le l (c K h)).trans (by grw [e, e])

theorem hull_map (l : 0 ≤ Λ) (f : Mat ι κ) : rawHull k Λ (N.map f) A' = rawHull k Λ N (A'.comap f) :=
  (hull_le_of_op l (·.map f) (fun _ => k.map) (excess_map_le₃ f) le_rfl (map_le_iff.2 le_rfl)).antisymm
    (hull_le_of_op l (·.comap f) (fun _ => k.comap) (excess_comap_le₄ f) (map_le_iff.1 le_rfl) le_rfl)

theorem hull_pack {Ψ : Ω.Sub (ι ⊕ κ)} (l : 0 ≤ Λ) (p : Packs Ψ Q) (c : k Ψ) : rawHull k Λ (pack Ψ N) (pack Ψ A) = rawHull k Λ (N ⊓ Q.pow ι) A := by
  refine (hull_le_of_op l (pack Ψ) (fun _ => k.pack c) (fun X Y => ?_) (p.pack_inf_base N).ge le_rfl).antisymm
    (hull_le_of_op l (unpack Ψ) (fun _ => k.unpack c) (fun _ _ => (p.exc_unpack_unpack ..).le) (p.unpack_pack N).ge ((p.unpack_pack A).trans_le inf_le_left))
  rw [← p.exc_unpack_unpack, p.unpack_pack, p.unpack_pack]
  have := Hulls.excess_submodular₄ X Y (Q.pow ι) (Q.pow ι)
  rw [excess_self₃] at this; linarith [exc_nonneg (X ⊔ Q.pow ι) (Y ⊔ Q.pow ι)]

theorem of_prod {P : Class Ω} (h : P (N.prod N')) : P N ∧ P N' :=
  ⟨by convert P.comap (f := .inl) h; ext; simp, by convert P.comap (f := .inr) h; ext; simp⟩

theorem hull_inf_pow_le {S : Set Site} (l : 0 ≤ Λ) (c : S.Countable) (n : On Sᶜ N) (a : On Sᶜ A) (q : k Q) (o : On S Q) :
    rawHull k Λ (N ⊓ Q.pow ι) A ≤ rawHull k Λ N A * rk Q := by
  have : Nonempty {K : Ω.Sub ι // k K} := ⟨⊤, k.top⟩
  nth_rw 2 [rawHull]; rw [Real.iInf_mul_of_nonneg (rk_nonneg Q)]
  refine le_ciInf fun ⟨K, h⟩ => ?_
  obtain ⟨g, f, off⟩ := exists_perm_off_family c (X := ![N, A]) (Fin.forall_fin_two.2 ⟨n, a⟩) fun _ : Unit => K
  have i := off (); have fn : perm g N = N := f 0; have fa : perm g A = A := f 1
  grw [unnormalisedHull_mono l le_rfl le_rfl (inf_le_left (b := Q.pow ι)), rawHull_le l (k.inf (k.perm_mem g h) (k.pow q))]
  rw [excess_inf_pow₃ (by sites) (by sites), excess_inf_pow₃ (by sites) (by sites), ← (perm g).excess_hom_eq N K, ← (perm g).excess_hom_eq K A, fn, fa]; linarith

theorem hull_inf_pow [Complete Ω] (r : k.Rich) (l : 0 ≤ Λ) (n : Indep N Q) (a : Indep A Q) (q : k Q) :
    rawHull k Λ (N ⊓ Q.pow ι) A = rawHull k Λ N A * rk Q := by
  obtain ⟨T, S, t, c, d, x, o⟩ := Indep.exists_countable (X := N.prod A) (Y := Q) (by sites)
  obtain ⟨x, y⟩ := of_prod x
  obtain ⟨P, p, off, h⟩ := r.exists_isCompl_off (le_baseConstantPart q) t (by sites)
  obtain ⟨U, ul, uc, u⟩ := On.exists_countable off
  have h₁ := hull_inf_pow_le (N := N) (A := A) l c (by sites) (by sites) q o
  have h₂ := hull_inf_pow_le (N := N) (A := A) l uc (by sites) (by sites) p u
  have h₃ := unnormalisedHull_sup_le (k := k) l (N ⊓ Q.pow ι) (N ⊓ P.pow ι) A
  rw [← inf_pow_sup n (by sites), h.sup_eq_top, show (⊤ : Ω.Sub Unit).pow ι = ⊤ by simp, inf_top_eq] at h₃
  have : rk P = 1 - rk Q := by have := rk_sup_add_inf Q P; simp [h.sup_eq_top, h.inf_eq_bot] at this; linarith
  rw [this] at h₂; linarith

variable (k) in
structure Test where
  M : Ω.Sub Unit
  B : Ω.Sub Unit
  price : ℝ
  const : k M
  pos : 0 < exc M B
  nonneg : 0 ≤ price

variable (k) in
def fresh : Filter (Test k) where
  sets := {s | ∃ R : Set Site, R.Countable ∧ ∀ t : Test k, On Rᶜ t.M → On Rᶜ t.B → t ∈ s}
  univ_sets := ⟨∅, by simp⟩
  sets_of_superset h l := h.imp fun _ h => ⟨h.1, fun t m b => l (h.2 t m b)⟩
  inter_sets := fun ⟨R, c, h⟩ ⟨R', c', h'⟩ => ⟨R ∪ R', c.union c', fun t m b => ⟨h t (by sites) (by sites), h' t (by sites) (by sites)⟩⟩

theorem fresh_off (X : Ω.Sub ι) : ∀ᶠ t in fresh k, Indep X t.M ∧ Indep X t.B :=
  let ⟨R, _, c, o⟩ := On.exists_countable (on_univ X); ⟨R, c, fun _ m b => ⟨On.indep_compl o m, On.indep_compl o b⟩⟩

def Test.pair (t : Test k) (N A : Ω.Sub ι) : ℝ := rawHull k t.price (N ⊓ t.M.pow ι) (A ⊔ t.B.pow ι) / exc t.M t.B

def Test.system (t : Test k) (X : Sys Ω) : ℝ := (X * sys t.M t.B).hull k t.price

theorem test_unit (N A : Ω.Sub Unit) (p : 0 < exc N A) : ∀ᶠ t in fresh k, exc N A * t.system (sys N A) = t.pair N A := by
  obtain ⟨R, c, n, a⟩ := Sys.exists_sites N A
  refine ⟨R, c, fun t m b => ?_⟩
  have := t.pos
  simp only [Set.mem_ofPred, Test.system, Test.pair, sys_mul n a m b, Sys.hull_sys, excess_inf_sup_of_on_compl₂ n a m b, pow_unit]; field_simp

theorem test_zero (t : Test k) (n : k N) (l : N ≤ A) : t.pair N A = 0 := by
  rw [Test.pair, unnormalisedHull_eq_zero (k.inf n (k.pow t.const)) t.nonneg (by order), zero_div]

theorem test_kernel (n : k N) (A) : ∀ᶠ t in fresh k, t.pair N A = t.pair N (N ⊓ A) := by
  filter_upwards [fresh_off N, fresh_off A] with t i j
  refine congrArg (· / _) (unnormalisedHull_congr (k.inf n (k.pow t.const)) t.nonneg ?_)
  rw [inf_sup_pow i.2 j.2]; order

theorem test_map (f : Mat ι κ) (N : Ω.Sub ι) (A' : Ω.Sub κ) : ∀ᶠ t in fresh k, t.pair (N.map f) A' = t.pair N (A'.comap f) := by
  filter_upwards [fresh_off N, fresh_off A'] with t i j
  rw [Test.pair, ← map_inf_pow i.1, hull_map t.nonneg, comap_sup_pow j.2]; rfl

theorem test_submodular (N A N' A' : Ω.Sub ι) : ∀ᶠ t in fresh k, t.pair (N ⊔ N') (A ⊔ A') + t.pair (N ⊓ N') (A ⊓ A') ≤ t.pair N A + t.pair N' A' := by
  filter_upwards [fresh_off N, fresh_off A, fresh_off N', fresh_off A'] with t n a n' a'
  simp only [Test.pair, ← add_div]
  refine div_le_div_of_nonneg_right ?_ t.pos.le
  rw [sup_inf_pow n.1 n'.1, inf_sup_pow a.2 a'.2, sup_sup_distrib_right A, inf_inf_distrib_right N]; exact unnormalisedHull_submodular t.nonneg ..

theorem test_pieces (n : k N) (c : k K) (l : K ≤ N) (A) : ∀ᶠ t in fresh k, t.pair K A + t.pair N (A ⊔ K) ≤ t.pair N A := .of_forall fun t => by
  simp only [Test.pair, ← add_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ (unnormalisedHull_add_quot (k.inf c (k.pow t.const)) t.nonneg (inf_le_inf_right _ l) _)) t.pos.le
  exact add_le_add le_rfl (unnormalisedHull_mono t.nonneg le_rfl le_rfl (by order))

variable [Complete Ω] (r : k.Rich)
include r

theorem test_inf_pow (n : Indep N Q) (a : Indep A Q) (q : k Q) : ∀ᶠ t in fresh k, t.pair (N ⊓ Q.pow ι) A = rk Q * t.pair N A := by
  filter_upwards [fresh_off Q] with t ⟨m, b⟩
  rw [Test.pair, inf_right_comm, hull_inf_pow r t.nonneg (by sites) (by sites) q, Test.pair]; ring

omit r in
theorem test_pack {Ψ : Ω.Sub (ι ⊕ κ)} (p : Packs Ψ Q) (c : k Ψ) (a : Indep A Q) (N) :
    ∀ᶠ t in fresh k, t.pair (pack Ψ N) (pack Ψ A) = t.pair (N ⊓ Q.pow ι) A := by
  filter_upwards [fresh_off Ψ, fresh_off Q] with t i ⟨m, b⟩
  rw [Test.pair, ← p.pack_inf_pow i.1, ← p.pack_pow i.2, ← p.pack_sup a (by sites), hull_pack t.nonneg p c, inf_right_comm]; rfl

end Maass.Pairs
