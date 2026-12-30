import Gln.GaussianModel.SteinbergForms.Model.Restriction.Descent
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.RationalityCriterion

noncomputable section
namespace SteinbergForms.Definite.Wang.FrameExtension
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Copying Filter Topology Generation SteinbergForms.Variety SteinbergForms.Frame

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {H G : DimGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : SteinbergForms.Variety Ω G P} {S' : SteinbergForms.Variety Ω' G P'} {T T' : SteinbergForms.Frame Ω G P}

theorem frame_inj (e : S.Ext S') (m : T ∈ S.frames) (m' : T' ∈ S.frames) (h : e.frame T = e.frame T') : T = T' :=
  SteinbergForms.Frame.ext (e.emb.eq_iff.1 (by rw [← e.space_eq m, h, e.space_eq m'])) (funext₂ fun _ _ => e.emb.eq_iff.1 (by rw [← e.K_eq m, h, e.K_eq m']))
    (by rw [← e.width_eq m, h, e.width_eq m']) (by rw [← e.unit_eq m, h, e.unit_eq m']) (by rw [← e.sites_eq m, h, e.sites_eq m'])

theorem exists_cosets (f : OpenHom H G) (ψ : Cell G) : ∃ s : Finset G, (s.sup fun g => (f.push (f.pull (ψ.about g⁻¹))).about g) = ψ := by
  obtain ⟨s, c⟩ := ψ.isCompact_supp.elim_finite_subcover (fun g : G => (· * g⁻¹) ⁻¹' Set.range f) (fun _ => f.isOpenEmbedding.2.preimage (continuous_mul_const _))
    fun g _ => Set.mem_iUnion.2 ⟨g, 1, by simp⟩
  refine ⟨s, Cell.ext fun u a => ?_⟩
  simp only [Cell.mem_finsetSup, Cell.mem_about, OpenHom.mem_push, OpenHom.mem_pull]
  refine ⟨fun ⟨g, _, v, m, e⟩ => by simpa [e] using m, fun m => ?_⟩
  obtain ⟨g, i, v, e⟩ := Set.mem_iUnion₂.1 (c (Cell.mem_supp m))
  exact ⟨g, i, v, by simpa [e], e⟩

theorem push_app {f : OpenHom H G} {τ : Scaling H} {t : G} (one : τ.scale = 1) (h : ∀ g, f (τ.aut g) = t⁻¹ * f g * t) (ψ) :
    t • f.push (τ.app ψ) = (f.push ψ).about t := Cell.ext fun u a => by
  rw [Cell.mem_translate, Cell.mem_about, f.mem_push, f.mem_push, τ.aut.surjective.exists]
  simp [one, h, mul_assoc, eq_mul_inv_iff_mul_eq]

variable [IsRich Ω]

theorem frame_ext (v : S.Var) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (w : T.width = T'.width) (s : T.sites = T'.sites) (k : ∀ ψ, T.K v.pt ψ = T'.K v.pt ψ) :
    T = T' := by
  have e : T.space = T'.space := by simpa only [SteinbergForms.Frame.K_zero] using k 0
  suffices ∀ ψ x, T.K x ψ = T'.K x ψ from
    SteinbergForms.Frame.ext e (funext₂ fun _ _ => this ..) w (by simpa [e, w, T'.rk_space, (G.vol_pos T'.width_pos).ne'] using T.rk_space.symm) s
  refine cell_induction univ_mem S.nhd_mem (by simp [SteinbergForms.Frame.K_zero, e]) (fun _ _ a c x => by simp [SteinbergForms.Frame.K_sup, a, c]) fun ψ j t _ x => ?_
  obtain ⟨W, n, f, -, d⟩ := v.exists_fits_off T.countable t 0
  obtain ⟨g, c, -⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
  simp only [← SteinbergForms.Frame.K_smul]
  refine eq_of_forall_dist_le fun ε p => (eventually_const (f := G.thin)).1 ?_
  filter_upwards [dist_core (v.subset m) f c (half_pos p), dist_core (v.subset m') f (s ▸ c) (half_pos p), S.thin_fits (v.subset m),
    S.thin_fits (v.subset m'), S.thin_fits f.mem] with α a a' f f' o
  obtain ⟨_, a, a'⟩ := (a.and a').exists
  have key {X} (c : v.const X) : X ≤ T.D W α ↔ X ≤ T'.D W α := by
    simp only [v.le_D_iff m n d.symm f o c, v.le_D_iff m' n (s ▸ d.symm) f' o c, SteinbergForms.Frame.box, k, e]
  rw [((key (v.const_D m n d.symm f o)).1 le_rfl).antisymm ((key (v.const_D m' n (s ▸ d.symm) f' o)).2 le_rfl), e] at a
  exact (dist_triangle_right ..).trans ((add_lt_add (a _) (a' _)).le.trans_eq (add_halves ε))

theorem exists_copy {f : OpenHom H G} {A : SteinbergForms.Frame Ω H (f.Points P)} (h : (f.frame T).IsCopy A) : ∃ U, T.IsCopy U ∧ f.frame U = A := by
  classical
  choose s sup using exists_cosets f
  let E (x : P) (ψ : Cell G) (g : G) : Key H (f.Points P) := .K (f.pt.symm (g • x)) (f.pull (ψ.about g⁻¹))
  let K (A : SteinbergForms.Frame Ω H (f.Points P)) (x ψ) := A.space ⊓ (s ψ).inf fun g => A.term (E x ψ g)
  have old (x ψ) : T.K x ψ = K (f.frame T) x ψ := (congrArg _ (sup ψ).symm).trans (by simp only [SteinbergForms.Frame.K_finsetSup, ← SteinbergForms.Frame.K_smul]; rfl)
  have same (x ψ) : Same (fun _ : Unit => f.frame T) (fun _ => A) ∅ (T.K x ψ) (K A x ψ) := old x ψ ▸ .inf (.term () .space) (.finsetInf fun _ _ => .term () _)
  have eq {X X' Y Y' : Ω.Sub Unit} (a : Same (fun _ : Unit => f.frame T) (fun _ => A) ∅ X Y) (b : Same (fun _ : Unit => f.frame T) (fun _ => A) ∅ X' Y') (e : X = X')
      (l : Y ≤ A.space) (l' : Y' ≤ A.space) : Y = Y' := (h.single.le a b (by simpa [joint]) e.le).antisymm (h.single.le b a (by simpa [joint]) e.ge)
  refine ⟨{ A with
    K := K A
    on_K _ _ := (On _).inf A.on_space (Class.finsetInf _ fun _ _ => A.on_term _)
    rk_space := f.vol_eq ▸ A.rk_space
    K_zero x := eq (same ..) (.term () .space) (T.K_zero x) inf_le_left le_rfl
    K_sup x ψ φ := eq (same ..) ((same ..).inf (same ..)) (T.K_sup ..) inf_le_left (inf_le_of_left_le inf_le_left)
    K_smul g x ψ := eq (same ..) (same ..) (T.K_smul ..) inf_le_left inf_le_left
    exc_le x ψ φ l := ?_ }, ⟨h.width, fun n x ψ δ p => nearIso_iff.2 fun R c => ?_⟩,
    SteinbergForms.Frame.ext rfl (funext₂ fun x ψ => eq (same ..) (.term () (.K x ψ)) rfl inf_le_left (A.K_le ..)) rfl rfl rfl⟩
  · have e := h.single.excess_div_prod_unit_eq (same x ψ) (same x φ) (by simp [joint]) (by simp [joint, K])
    simp only [Fintype.prod_unique] at e
    rw [← div_le_iff₀' A.unit_pos, e]; exact (div_le_iff₀' T.unit_pos).2 (T.exc_le x l)
  obtain ⟨t, sub⟩ := Finite.exists_le (s <| ψ ·)
  obtain ⟨Q, Q', Θ, q, q', w⟩ := nearIso_iff.1 (h.nearIso (δ := δ / (t.card + 1)) (fun i : Fin n × t => E (x i.1) (ψ i.1) i.2) (by positivity)) R c
  refine ⟨Q, Q', Θ, q, q', w.mem, w.ne, w.iso, fun i => ?_⟩
  have k (u) (l : u ⊆ t) : dist (Θ.relImage (T.space ⊓ (u.inf fun g => (f.frame T).term (E (x i) (ψ i) g)) ⊓ Q))
      (A.space ⊓ (u.inf fun g => A.term (E (x i) (ψ i) g)) ⊓ Q') ≤ u.card * (δ / (t.card + 1) * rk (T.space ⊓ Q)) := by
    have d (a b c q : Ω.Sub Unit) : a ⊓ (b ⊓ c) ⊓ q = a ⊓ c ⊓ q ⊓ (b ⊓ q) := by ac_rfl
    induction u using Finset.induction with
    | empty => simpa using w.iso.relImage_source
    | insert g u n k =>
      rw [Finset.insert_subset_iff] at l
      rw [Finset.inf_insert, Finset.inf_insert, d, d, w.iso.relImage_inf bot_le, Finset.card_insert_of_notMem n, Nat.cast_succ, add_one_mul]
      exact (dist_inf_inf ..).trans (add_le_add (k l.2) (w.near (i, ⟨g, l.1⟩)))
  rw [old]; refine (k _ (sub i)).trans ?_
  rw [← mul_assoc, mul_div_left_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.le (div_le_one_of_le₀ (mod_cast (Finset.card_le_card (sub i)).trans (Nat.le_succ _)) (by positivity))) (rk_nonneg _)

end SteinbergForms.Definite.Wang.FrameExtension
