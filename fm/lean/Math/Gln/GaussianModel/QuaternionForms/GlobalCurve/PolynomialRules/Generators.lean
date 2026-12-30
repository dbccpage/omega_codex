import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Pairing

noncomputable section
namespace QuaternionForms.Global.Polys
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite
open GaussianFoundations (Flow)
variable {L S : Type} [CField L] [NRing S] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {β γ A B C P Q : Profile Z}
  {j : ℕ → Entire L} {v : Poly (Entire L)} {w : ℕ} {c : Const L →ᵣ S} (x y : Var c) {T : Kernels α} {f : Two L} (R : Rules α κ)

theorem pairing_self {X : Submodule Lᵐᵒᵖ (Poly L)} (k : Kills X w (j ·)) (m : ofEnt v ∈ X) (l : v ∈ width _ w) : pairing x x j v = 0 := by
  have : ∑ n ∈ .range w, j n * v n = 0 := CSubring.Ty.ext ((map_sum (entire L).incl ..).trans (k _ m (by simpa)))
  simpa [pairing_eq x x l] using congrArg x.hom this

theorem Exact.pairing_self (k : Exact T β j) (m : v ∈ entPart (T.K β)) : pairing x x j v = 0 :=
  let ⟨w, l⟩ := (eventually_width v).exists; Polys.pairing_self x (k w) m l

@[simp] theorem pairing_single (n) : pairing x y j (.single n 1) = x (j n) := by simp [pairing]

theorem eventually_mem (h : β.FitsInside Q P) : ∀ᶠ γ in Profile.thin 1, ∀ {w v j'} {j : ℕ → Entire L} {b : ℕ → _}, Kills (R.T.K' β) w (j ·) →
    v ∈ R.T.lat P w → Exact R.T γ j' → .span _ (range b) = entPart (R.K Q) → j' ⫫ R.swap • R.frame → ⇑v ⫫ R.frame → ⇑v ⫫ j' →
      (∀ l, j ⫫ entry j' (b l)) → ∀ m, entry j v * Two.x L (j' m) ∈ hull (Two.base L) (⨆ l, img (entry j' (b l))) := by
  obtain ⟨B, _, _, l, q, p, h⟩ := h.exists_room
  filter_upwards [Profile.tendsto_adj_thin_one.eventually l.thin_right] with γ t w v j' j b k m e s a a₁ a₂ a₃ i
  rw [← pairing_single _ (Two.y L)]
  refine mul_mem_of_form _ _ R _ (A := 0) (h.mono le_rfl q.le p.le) m (by simp) a₁ a₂ (fun w' d m r => ?_) fun n u m => ?_
  · obtain ⟨u, m, e⟩ := form_eq (j := j) (Two.x L) (Two.x L) R t m r (e w') a
    simp [e, pairing_self _ k m.1 (mem_lat.1 m).2]
  refine RIdeal.mem_stab_iSup (fun l => (NHom.apart _ ((a₃ l).apply n)).comm.mem_stab) _ ?_
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (s.ge (zero_add Q ▸ m))
  rw [map_finsuppSum]
  exact sum_mem fun l _ => Submodule.mem_iSup_of_mem l (mem_img.2 ⟨_, pairing_mul _ _ (c l).unop⟩)

theorem copy_mem_hull {ι : Type} {s : ι → Two L} (m : f ∈ hull (Two.base L) (⨆ i, img (s i))) (g : 𝔖) :
    g • f ∈ hull (Two.base L) (⨆ i, img ((g • s) i)) :=
  smul_mem_hull m g fun _ m => le_hull (by simpa using RIdeal.smul_mem_copy (g := g) |>.2 m)

variable {p : Profile Z → Profile Z → Prop}

theorem exists_gens (h : ∀ Q, P ⋐ Q → ∀ᶠ γ in Profile.thin 1, p Q γ) : ∃ (ι : Type) (_ : Countable ι) (s : ι → Two L),
    (∀ i, ∃ Q γ j v, Profile.FitsInside γ P Q ∧ p Q γ ∧ Exact R.T γ j ∧ v ∈ entPart (R.K Q) ∧ s i = entry j v) ∧
      R.T.ideal P ≤ hull (Two.base L) (⨆ i, img (s i)) := by
  obtain ⟨D, c, -, between⟩ := Profile.exists_countable (D := Z)
  have := c.to_subtype
  obtain ⟨γ, t, u⟩ := exists_seq_forall_of_frequently (eventually_unit R).frequently
  choose N J u a using u
  choose b span a' using exists_basis R.T
  let I := {i : D × ℕ // (γ i.2).FitsInside P i.1 ∧ p i.1 (γ i.2)}
  let s (i : Σ i : I, Fin (N i.1.2) × ℕ) := entry (J _ i.2.1) (b i.1.1.1 i.2.2)
  have off : s ⫫ R.swap • R.frame := pi_apart_frame.2 fun _ => pairing_apart _ _ ((a _).apply _) ((a' _).apply _)
  have mem Q l : b Q l ∈ entPart (R.K Q) := (span Q).le (Submodule.subset_span ⟨l, rfl⟩)
  have key {β P' f} (k : Profile.FitsInside β P P') (m : f ∈ R.T.entries β P') {g g' : 𝔖} (d : g • f ⫫ g' • s) :
      g • f ∈ hull (Two.base L) (⨆ i, img ((g' • s) i)) := by
    obtain ⟨_, _, _, l₁, l₂, l₃, k⟩ := k.exists_room
    obtain ⟨Q, q, l, l'⟩ := between _ _ l₂
    obtain ⟨n, o, e⟩ := (t.eventually ((l.thin_left.and (h Q l)).and (eventually_mem R (k.mono l₁.le l'.le l₃.le)))).exists
    obtain ⟨g₀, w, j, v, k, m, d₁, d₂, eq⟩ := exists_outer (z := (R.frame, s, J n)) m (prod_apart.2 ⟨R.apart, prod_apart.2 ⟨off, a n⟩⟩)
    simp only [apart_prod] at d₁ d₂
    obtain ⟨π, e₁, e₂⟩ := (pairing_apart (Two.x L) (Two.y L) d₁.2.1 d₂.2.1).exists_glue (g := g * g₀⁻¹) (h := g') (by simpa [← eq, mul_smul])
    rw [← e₂, show g • f = π • entry j v by rw [e₁]; simp [← eq, mul_smul]]
    refine copy_mem_hull ?_ π
    obtain ⟨ex, r, r', one⟩ := u n
    rw [← mul_one (entry j v), ← map_one (Two.x L).hom, ← one, map_sum, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [map_mul, ← mul_assoc]
    let idx l : Σ i : I, Fin (N i.1.2) × ℕ := ⟨⟨(⟨Q, q⟩, n), o⟩, i, l⟩
    exact RIdeal.mul_mem (hull_mono (iSup_comp_le (fun i => img (s i)) idx)
      (e k m (ex i) (span Q) ((a n).apply i) d₂.1 (d₂.2.2.symm.apply i).symm (fun l => (d₁.2.1.symm.apply (idx l)).symm) _)) _
  refine ⟨_, inferInstance, s, fun i => ⟨_, _, _, _, i.1.2.1, i.1.2.2, (u _).1 _, mem .., rfl⟩, hull_le (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨β, P', r, g, k, f, m, rfl⟩
  obtain ⟨π, -, d⟩ := (apart_unit (z := (g • f, r, s))).symm.exists_copy s
  simp only [apart_prod] at d
  refine mul_mem_hull (key k m d.1.symm) r fun a m => iSup_le (a := hull _ _) (fun i => img_le.2 ?_)
    (RIdeal.mem_stab_iSup (fun i => (d.2.1.apply i).symm.comm.mem_stab) a m)
  simpa using key (g := π) (g' := 1) i.1.2.1 (((u _).1 i.2.1).entry_mem (mem _ i.2.2)) (by simpa using d.2.2.apply i)

theorem mul_mem_of_gens (h : ∀ Q, P ⋐ Q → ∀ᶠ γ in Profile.thin 1, p Q γ) (m : f ∈ R.T.ideal P) {r : S} {J : RIdeal S}
    (k : ∀ Q γ j v (g : 𝔖), Profile.FitsInside γ P Q → p Q γ → Exact R.T γ j → v ∈ entPart (R.K Q) → g • pairing x y j v ⫫ r →
      g • pairing x y j v * r ∈ hull c J) : r * x.pair y f ∈ hull c J := by
  obtain ⟨ι, _, s, e, l⟩ := exists_gens R h
  obtain ⟨g, -, d⟩ := (apart_unit (z := r)).symm.exists_copy s
  have := copy_mem_hull (l (copy_mem_ideal g⁻¹ m)) g
  rw [smul_inv_smul] at this
  refine mul_mem_hull (map_mem_hull this (x.pair y) (by simp) fun _ m => le_hull (RIdeal.mem_push _ m)) r (show _ ≤ (hull c J).colon r from ?_)
  simp only [RIdeal.push_iSup, RIdeal.push_img, iSup_le_iff, img_le, RIdeal.mem_colon]
  intro i
  obtain ⟨Q, γ, j, v, h₁, h₂, h₃, h₄, e⟩ := e i
  have d := NHom.apart (x.pair y) (d.apply i)
  rw [Pi.smul_apply, map_smul, e, pair_entry] at d ⊢
  exact d.comm.eq ▸ k Q γ j v g h₁ h₂ h₃ h₄ d

theorem mul_mem_push (m : f ∈ R.T.ideal P) (r : S) : r * x.pair y f ∈ hull c (.push (x.pair y) (R.T.ideal P)) :=
  mul_mem_of_gens x y R (p := fun _ _ => True) (by simp) m fun _ _ _ _ g h _ e m _ => le_hull <| RIdeal.mul_mem
    (by simpa using RIdeal.mem_push (x.pair y) (copy_mem_ideal g (mem_ideal h (e.entry_mem m)))) _

theorem binomial (h : B.FitsInside C P) (m : f ∈ R.T.ideal P) {f'} (m' : f' ∈ R.T.ideal A) (x₂ : Var c) :
    x.pair y f * x₂.pair y f' ∈ hull c (RIdeal.push (x.pair x₂) (R.T.ideal B) ⊔ RIdeal.push (x₂.pair y) (R.T.ideal (A + C))) := by
  obtain ⟨B₁, C', _, b, l, p, h⟩ := h.exists_room
  obtain ⟨B₀, b₀, b₁⟩ := b.exists_between
  refine mul_mem_of_gens x₂ y R (fun Q k => (Profile.tendsto_adj_thin_one.eventually b₁.thin_right).and (k.add l).thin_left) m'
    fun Q γ j' u g' _ t e' k' _ => mul_mem_of_gens x y R (fun _ k => b₀.thin_left.mono fun _ h => And.intro k h) m fun P' β j v g _ s e k d => ?_
  obtain ⟨π', fix, a⟩ := R.apart.exists_copy (j', ⇑u)
  obtain ⟨π, w, i, v', o, n, d₁, d₂, eq⟩ := exists_outer (e.entry_mem k) (prod_apart.2 ⟨R.apart, a⟩)
  simp only [Prod.smul_mk, apart_prod, prod_apart] at a d₁ d₂
  replace eq : π • pairing x y j v = pairing x y i v' := by simpa using congrArg (x.pair y) eq
  obtain ⟨τ, e₁, e₂⟩ := (pairing_apart x y (pairing_apart x₂ y (v := π' • u) d₁.2.1.symm d₁.2.2.symm).symm
    (pairing_apart x₂ y d₂.2.1.symm d₂.2.2.symm).symm).exists_glue (g := g * π⁻¹) (h := g' * π'⁻¹) (by simpa [← eq, ← copy_pairing, mul_smul])
  rw [show g • pairing x y j v * g' • pairing x₂ y j' u = τ • (pairing x y i v' * pairing x₂ y (π' • j') (π' • u)) by
    rw [smul_mul', e₁, e₂]; simp [← eq, ← copy_pairing, mul_smul]]
  have copy (x y : Var c) P : τ • RIdeal.push (x.pair y) (R.T.ideal P) ≤ .push (x.pair y) (R.T.ideal P) := by
    rw [RIdeal.copy_eq_push, RIdeal.gc _ _ _, RIdeal.push_le]; intro _ m; simpa using RIdeal.mem_push (x.pair y) (copy_mem_ideal τ m)
  refine smul_mem_hull (hull_hull.le ?_) τ (RIdeal.copy_le.1 ((RIdeal.copy_sup.trans_le (sup_le_sup (copy ..) (copy ..))).trans le_hull))
  refine mul_mem_of_form x y R x₂ (A := Q) (h.mono le_rfl le_rfl (p.trans s.1).le) n (by simpa [ofEnt_copy] using R.smul_mem fix k') d₂.1 d₂.2.1
    (fun w' d m r => le_hull (Submodule.mem_sup_left ?_)) fun _ _ m => hull_mono le_sup_right ?_
  · simpa using RIdeal.mem_push (x.pair x₂) (form_mem R s.2 t.1 m r o (e'.copy fix w') a.1)
  · simpa using mul_mem_push x₂ y R (mem_ideal t.2 ((e'.copy fix).entry_mem m)) _

theorem adj_mem : f ∈ R.T.ideal P → (Two.y L).pair (Two.x L) f ∈ R.T.ideal P.adj := map_mem_ideal _ _ fun β P' h f m => by
  obtain ⟨_, Q, P₁, b, q, p, h⟩ := h.exists_room
  obtain ⟨P₂, p₁, p₂⟩ := p.exists_between
  obtain ⟨γ, t, t', n, J, ⟨ex, r, r', one⟩, a⟩ := (q.adj.thin_left.and (p₂.thin_right.and (eventually_unit R))).exists
  obtain ⟨g, w, j, v, k, m, d₁, d₂, eq⟩ := exists_outer m (prod_apart.2 ⟨R.apart, a⟩)
  rw [apart_prod] at d₁ d₂
  rw [← copy_mem_ideal_iff g, ← map_smul, eq, pair_entry, ← mul_one (pairing _ _ j v), ← map_one (Two.x L).hom, ← one, map_sum, Finset.mul_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, ← mul_assoc, ← pairing_single (j := J i) _ (Two.x L)]
  exact RIdeal.mul_mem (hull_ideal.le (mul_mem_of_form _ _ R _ (A := 0) t' m (by simp) d₂.1 (d₂.2.symm.apply i).symm
    (fun w' d m r => form_mem_adj R t (h.mono b.le le_rfl le_rfl).adj p₁ m r k (ex i w') d₁.1 (d₁.2.symm.apply i).symm)
    fun _ _ m => by simp [(ex i).pairing_self _ (zero_add γ ▸ m)])) _

theorem ideal_zero : R.T.ideal 0 = ⊤ := by
  obtain ⟨γ, n, J, ⟨ex, r, r', one⟩, -⟩ := (eventually_unit R).exists
  rw [RIdeal.eq_top_iff, ← map_one (Two.x L).hom, ← one, map_sum]
  exact sum_mem fun i _ => by
    simpa using RIdeal.mul_mem (mem_ideal (γ.fitsInside_zero_right 0) ((ex i).entry_mem (v := .single (r i) 1) (by simp))) (Two.x L (r' i))

theorem shift_mem (τ : Z) : f ∈ T.ideal P → (Two.x L).pair (α.move τ (Two.y L)) f ∈ T.ideal (P.shift τ) := map_mem_ideal _ _ <| by
  rintro β Q h _ ⟨w, j, v, k, m, rfl⟩
  refine mem_ideal (h.shift τ) ⟨w, j, v.mapRange (α.ent τ) (map_zero _), k,
    ⟨(congrArg (· ∈ T.K _) (by ext; simp)).mp (T.shift_mem τ m.1), mem_width.2 fun n l => ?_⟩, by simp⟩
  simpa using congrArg (α τ) (mem_width.1 m.2 n l)

theorem diagonal (h : 0 < P 1) (m : f ∈ T.ideal P) : (Var.id L).pair (.id L) f = 0 := by
  have := map_mem_hull m ((Var.id L).pair (.id L)) (Var.pair_base _ _) (J' := ⊥) <| Submodule.span_le (p := RIdeal.pull _ (hull _ ⊥)).2 <| by
    rintro _ ⟨β, Q, r, g, l, f, m, rfl⟩
    obtain ⟨w, j, v, k, o, n, rfl⟩ := mem_entries.1 m
    have : β ≤ Q := fun σ => (β.nonneg σ).eq_or_lt.elim (· ▸ Q.nonneg σ) fun p =>
      le_of_add_le_of_nonneg_left (by simpa using l.fits σ 1 p h) (div_pos h (expPosition_pos σ)).le
    simp [pairing_self _ k (T.anti this o) n]
  refine CSubring.Ty.ext (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_))
  simpa [small_iff] using this ε p

end QuaternionForms.Global.Polys
