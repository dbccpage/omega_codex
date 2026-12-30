import Gln.GaussianModel.RationalPoints.Height.HilbertSpace
import Gln.GaussianModel.RationalPoints.Elliptic.ScalarFields.Defs
import Gln.GaussianModel.RationalPoints.Curves.HeightPreservingCopies

noncomputable section
namespace GaussianFoundations.Points.Smear
open Lin.Sub Filter Topology Point TopologicalSpace
open scoped InnerProductSpace
variable {k : Type} [Field k] [Ground k] {L L' : Lin} [World L] [World L'] [Module k L.M] [Scalars k L] [Module k L'.M] [Scalars k L']
  {ι κ : Type} [Finite ι] [Finite κ] {P Q : Point k L'} {c : Copy L' L}

def back (c : Copy L' L) (P : Point k L') : Point k L := ofLine k (c (P line))

theorem back_line (d : c.dom (P line)) : back c P line = c (P line) := by
  have e {ι : Type} [Finite ι] (t : IntTerm ι) : t.eval (c (P line)) = c (t.eval (P line)) := by
    induction t <;> simp [*, IntTerm.mem _ _ d]
  obtain ⟨Q, h⟩ := (exists_point_iff k (X := c (P line))).2 fun n => by
    rw [IntRule.Holds, e, e]; exact c.emb.mono (IntTerm.mem _ _ d) (IntTerm.mem _ _ d) (P.holds n)
  rw [back, ← h, ofLine_line]

variable (φ : Ext L L') [φ.KeepsScalars k]

omit [Ground k] in
theorem eventually_keeps (f : Matrix κ ι k) : ∀ᶠ c : Copy L' L in φ.exactCopies, ∀ a i, c.emb.Keeps (f a i) :=
  eventually_all.2 fun a => eventually_all.2 fun i => (φ.exact_dom _).and (by simpa using φ.exact_fix (scalar L (f a i)))

theorem eventually_back (P : Point k L') (E : M k → Submodule k (ι → k)) : ∀ᶠ c : Copy L' L in φ.exactCopies, back c P E = c (P E) := by
  filter_upwards [φ.exact_dom (P line), eventually_keeps φ (formula E).f, eventually_keeps φ (formula E).g] with c d f g
  have m := c.dom.kcomap_of_entries (fun a i => (g a i).1) (c.dom.pi fun _ => d)
  rw [eq_eval, P.eq_eval E, back_line d, Formula.eval, Formula.eval, c.emb.map_scalarMap_of_entries f (c.dom.inf (by in_class) m),
    c.emb.map_inf (by in_class) m, c.emb.map_kcomap_of_entries g (c.dom.pi fun _ => d)]
  simp [d]

theorem eventually_bundle_back (p : Bdl (P line)) : ∀ᶠ c : Copy L' L in φ.exactCopies, Bdl (back c P line) :=
  (φ.exact_dom (P line)).mono fun c d => back_line d ▸ (c.ht_le d p).1

theorem eventually_canonical (p : Bdl (P line)) : ∀ᶠ c : Copy L' L in φ.exactCopies, (back c P).canonical = P.canonical := by
  have (r : ℕ) : ∀ᶠ c : Copy L' L in φ.exactCopies, (back c P).tateHeightQuotient r = P.tateHeightQuotient r := by
    filter_upwards [eventually_back φ P fun p => line (2 ^ r • p), φ.exact_dom (P fun p => line (2 ^ r • p)), φ.eventually_exact] with c e d x
    rw [tateHeightQuotient, e, x.ht_eq d (Point.mem p _), tateHeightQuotient]
  exact (eventually_countable_forall.2 this).mono fun _ e => congrArg (limUnder atTop) (funext e)

theorem eventually_pairing_of_indep (p : Bdl (P line)) (q : Bdl (Q line)) (i : Indep (P line) (Q line)) :
    ∀ᶠ c : Copy L' L in φ.exactCopies, ((back c P).pairing (back c Q)).re = (P.pairing Q).re := by
  obtain ⟨e⟩ := (Subbundle.line (k := k)).nonempty_presentation
  have j := joint_of_indep i
  filter_upwards [eventually_canonical φ p, eventually_canonical φ q, eventually_canonical φ (j.add_mem p q), eventually_bundle_back φ p, eventually_bundle_back φ q,
    φ.exact_dom (P line), φ.exact_dom (Q line), φ.exact_dom ((P + Q) line), φ.exact_dom (P e.E₁), φ.exact_dom (Q e.E₂),
    eventually_back φ P e.E₁, eventually_back φ Q e.E₂, eventually_keeps φ e.f] with c hP hQ h p' q' dP dQ d d₁ d₂ e₁ e₂ f
  have i' : Indep (back c P line) (back c Q line) := by rw [back_line dP, back_line dQ]; exact i.imp fun _ o => ⟨c.on dP o.1, c.on dQ o.2⟩
  have : back c (P + Q) = back c P + back c Q := Point.ext <| by
    rw [back_line d, j.add_apply e, (joint_of_indep i').add_apply e, c.emb.map_kcomap_of_entries f (by in_class), e₁, e₂,
      c.emb.map_sup (c.dom.left d₁) (c.dom.right d₂), c.emb.map_left d₁, c.emb.map_right d₂]
  rw [this, canonical_add p q i, canonical_add p' q' i'] at h; linarith

theorem eventually_pairing (p : Bdl (P line)) (q : Bdl (Q line)) :
    ∀ᶠ c : Copy L' L in φ.exactCopies, ((back c P).pairing (back c Q)).re = (P.pairing Q).re := by
  obtain ⟨g, i⟩ := exists_indep (P line) (Q line)
  filter_upwards [eventually_pairing_of_indep φ p (bundle_copy_line q g) (by simpa using i), eventually_bundle_back φ p, eventually_bundle_back φ q, φ.exact_dom (Q line)] with c h p' q' d
  have : back c (Q.copy g) = (back c Q).copy g := Point.ext <| by
    rw [back_line (by simpa using c.dom_perm g d), hom_apply, hom_apply, back_line d]; exact c.map_perm g d
  rwa [this, pairing_copy_right p q, pairing_copy_right p' q'] at h

theorem eventually_over {K : Class L} [K.HasScalars k] (p : Bdl (P line)) (a : φ.above K (P line)) :
    ∀ᶠ c : Copy L' L in φ.exactCopies, (back c P).Over K := by
  filter_upwards [eventually_bundle_back φ p, φ.exact_dom (P line), φ.exactCopies_le a] with c b d m using ⟨Point.mem (back_line d ▸ m), b⟩

theorem eventually_cls {K : Class L} [K.HasScalars k] (s : IsSeparable ((fun Q : Point k L => (Q.hom φ.toHom).cls) '' {Q | Q.Over K}))
    (p : Bdl (P line)) (a : φ.above K (P line)) : ∀ᶠ c : Copy L' L in φ.exactCopies, ((back c P).hom φ.toHom).cls = P.cls := by
  have b {Q : Point k L} (q : Q.Over K) : Bdl (Q.hom φ.toHom line) := by simpa using φ.bdl_iff.2 q.bdl
  have e {Q R : Point k L} (q : Q.Over K) (r : R.Over K) : ⟪(Q.hom φ.toHom).cls, (R.hom φ.toHom).cls⟫_ℂ = Q.pairing R :=
    (inner_cls (b q) (b r)).trans <| (ScalesHeights.pairing (φ := φ.toPHom ⊤) (c := 1) trivial q.bdl trivial r.bdl
      ⟨fun _ _ _ => trivial, fun g _ _ => φ.map_perm g _, fun _ => φ.bdl_iff.2, fun _ x => by simpa using φ.ht_eq x⟩).trans (by simp)
  obtain ⟨D, sub, n, dense⟩ := s.exists_countable_dense_subset
  have : ∀ᶠ c : Copy L' L in φ.exactCopies, ∀ v ∈ D, (⟪((back c P).hom φ.toHom).cls, v⟫_ℂ).re = (⟪P.cls, v⟫_ℂ).re :=
    (eventually_countable_ball n).2 fun v m => by
      obtain ⟨Q, q, rfl⟩ := sub m
      filter_upwards [eventually_pairing φ p (b q), eventually_over φ p a, φ.exact_fix (Q line)] with c h o f
      rw [e o q, inner_cls p (b q), ← h, back.eq_1 c (Q.hom _), hom_apply, f, ofLine_line]
  filter_upwards [this, eventually_pairing φ p p, eventually_over φ p a] with c h r o
  have t := Set.EqOn.closure h (by fun_prop) (by fun_prop) (dense ⟨_, o, rfl⟩)
  rw [← e o o, ← inner_cls p p] at r
  rw [← sub_eq_zero, ← re_inner_self_nonpos (𝕜 := ℂ), inner_sub_sub_self]
  have := inner_re_symm (𝕜 := ℂ) P.cls ((back c P).hom φ.toHom).cls
  simp only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re] at this t ⊢; linarith

end GaussianFoundations.Points.Smear
