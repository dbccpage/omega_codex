import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.ChainLifting
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.HilbertFunctionLinearity

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E₁ E' : Stage F} {K : Rounding F.first}
  {Δ : Deform F} {g t s e : Point} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {π : ∀ n, Shifted (E.M n) 0} {N N' : (K.on E).Sub} {R R' : (K.on E').Sub}

theorem sits_inf_sup {S Z B : E.Part} (a : Sits g (S ⊓ B) Z) (b : Sits g Z S) : Sits g (S ⊓ (Z ⊔ B)) Z := by
  have x := ((a.inf (.of_le (inf_le_right (a := S) (b := B)))).mono (inf_idem _).ge le_rfl).size_le
  have y := size_mono g (sup_le_sup_left (le_sup_right (a := Z) (b := B)) S)
  have z := ((b.inf (.of_le (le_sup_left (a := Z) (b := B)))).mono (inf_idem _).ge le_rfl).eq
  unfold Sits; linarith [size_mod g S (Z ⊔ B), size_mod g S B, size_mod g Z B, size_sub g (S ⊓ (Z ⊔ B)) Z]

theorem kernel_sup {κ : Type} {S Z B : E.Part} (a : Sits (g + e) (S ⊓ B) Z) (b : Sits (g + e) Z S) (z : κ → E.Scalar e) (s : Finset κ) :
    exc g ((S ⊔ B) ⊓ s.inf fun i => (z i).endo.comap (Z ⊔ B)) (Z ⊔ B) ≤ exc g (S ⊓ s.inf fun i => (z i).endo.comap Z) Z := by
  have self (I : E.Part) : I ≤ s.inf fun i => (z i).endo.comap I := Finset.le_inf fun i _ => (z i).endo.gc.le_u ((z i).map_le I)
  have key := (sits_kernel z s (sits_inf_sup a b)).mono (I' := S ⊓ s.inf fun i => (z i).endo.comap (Z ⊔ B)) (Finset.le_inf fun i m =>
    (inf_le_inf ((z i).endo.gc.le_u ((z i).map_le S)) (Finset.inf_le (f := fun i => (z i).endo.comap (Z ⊔ B)) m)).trans (z i).endo.gc.u_inf.ge) le_rfl
  have l := self (Z ⊔ B)
  generalize (s.inf fun i => (z i).endo.comap (Z ⊔ B)) = Q at key l
  refine (sits_inf_sup (S := Q) (Z := S ⊓ Q ⊔ B) (B := S) (.of_le (le_sup_of_le_left (inf_comm Q S).le)) (.of_le (sup_le inf_le_right (le_sup_right.trans l)))).mono
    (le_inf inf_le_right (inf_le_left.trans (sup_le le_sup_right (le_sup_of_le_left le_sup_right)))) le_rfl |>.excess_le_excess₂ (.of_le le_rfl) |>.trans ((excess_sup_sup_le₂ ..).trans ?_)
  rw [excess_self₂, add_zero]; exact (((Sits.of_le inf_le_left).inf key).mono (inf_idem _).ge le_rfl).excess_le_excess₂ (.of_le le_rfl)

theorem Follows.spans {c : Lat.Copy E E'} {I I'} (h : Follows (K := K) c g I I') (mod : IsModule (K.family E) g I) (y : e .round = 0) (z : e .rest = 0) :
    Agree (g + e) I' ((K.family E').span e I') := by
  obtain ⟨e, t, x, rfl⟩ : ∃ (e' : Point) (t : ℚ≥0), e' .slow = 0 ∧ Dir.slow.by t + e' = e := ⟨_, _, by simp, e.split⟩
  obtain ⟨J, J', j, a, a'⟩ := h.first
  obtain ⟨_, _, l, b, b'⟩ := h (Dir.slow.by t)
  have up {W : Stage F} {I J : (K.on W).Part} (j : (K.family W).Def g J) (a : Agree g I J) := (a.span (Dir.slow.by t)).trans ⟨.of_le (span_le ..), ((fine K W).plain j).sits_slow t⟩
  have len {W : Stage F} {J : (K.on W).Part} (j : (K.family W).Def g J) := ((fine K W).plain j).excess_add_slow_of_definable ((fine K W).plain (.bot j.has)) t
  have chain := excess_add_of_chain ((up j.2 a').2.mono (j.2.bot_le (fine ..)) le_rfl) (.of_le (span_le _ I'))
  rw [b'.exc (.refl (K.family E').bot), l.exc (tracks_bot l.1.has) le_rfl, (b.symm.trans (Agree.trans ⟨mod.gen _, .of_le (span_le ..)⟩ (up j.1 a))).exc (.refl _),
    (up j.2 a').exc (.refl (K.family E').bot), len j.1, len j.2, j.exc (tracks_bot j.1.has) le_rfl, right_eq_add] at chain
  have next := (h.add (Dir.slow.by t)).gen (mod.add (fine K E) _) x (by simpa using y) (by simpa using z)
  rw [← add_assoc]
  exact ⟨(next.1.trans (sits_span chain.le e)).mono le_rfl (sup_le_sup_right (span_span ..) _), .sup_le (.of_le (span_le ..)) (next.2.mono le_sup_right le_rfl)⟩

variable (K) in
structure IsCopy (c : Lat.Copy E E') (π : ∀ n, Shifted (E.M n) 0) (g : Point) (N : (K.on E).Sub) (R : (K.on E').Sub) : Prop where
  isModule : IsModule (K.family E) g (principal N)
  tame (t : Point) : N.IsTame (g + t)
  follows : Follows c g (principal N) (principal R ⊔ (K.family E').bot)
  inside : R ≤ part K fun n => c.hom (π n)
  base : (part K fun n => c.hom (π n)) ⊓ K.rel E' ≤ R

theorem IsCopy.add {c : Lat.Copy E E'} (h : IsCopy K c π g N R) (e) : IsCopy K c π (g + e) N R :=
  ⟨h.1.add (fine K E) e, fun t => (add_assoc g e t).symm ▸ h.2 _, h.3.add e, h.4, h.5⟩

theorem tame_of_def (h : (K.family E).Def g (principal N)) (t) : N.IsTame (g + t) := by
  have := h.isTame (fine ..)
  rw [Union.large_principal, frequently_pure] at this; exact this t

theorem isCopy_bot (c : Lat.Copy E E') (π) (p : (K.family E).Has g) : IsCopy K c π g (K.rel E) ((part K fun n => c.hom (π n)) ⊓ K.rel E') :=
  ⟨⟨⟨_, .bot p, .refl _⟩, fun e => ((fine K E).gen e p).le⟩, tame_of_def (.bot p),
    fun t => ⟨_, _, copies_bot (p.add t), .refl _, .of_eq (sup_of_le_right (Order.Ideal.principal_le_iff.2 (Order.Ideal.mem_principal.2 inf_le_right)))⟩, inf_le_left, le_rfl⟩

theorem isCopy_top (c : Lat.Copy E E') (π) (p : (K.family E).Has g) : IsCopy K c π g (part K π ⊔ K.rel E) (part K fun n => c.hom (π n)) := by
  refine ⟨?_, tame_of_def ?_, ?_, le_rfl, inf_le_left⟩ <;> rw [principal_sup]
  exacts [isModule_crown K π p, def_crown π p, fun t => ⟨_, _, copies_crown c π (p.add t), .refl _, .refl _⟩]

def source (s g : Point) (i : Fin m) : Point := g + (i.rev.1 + 1) • s

theorem source_add (s g) (i : Fin m) : source s g i + i.1 • s = g + m • s := by rw [source, add_assoc, ← add_smul, Fin.val_rev]; congr 2; omega

theorem source_up (s g) (i : Fin m) : source s g i + m • s = g + (i.rev.1 + 1 + m) • s := by rw [source, add_assoc, ← add_smul]

namespace IsCopy

variable {L : Lift s m C ν E₁ E'} {c₁ : Lat.Copy E E₁} (h : IsCopy K (c₁.trans L.copy) π g N R) (σ : Bool)
include h

theorem has : (K.family E').Has g := let ⟨_, _, c, _⟩ := h.follows.first; c.2.has

theorem corner (t) : Sits t (principal R) (principal (part K (corner L.copy))) := (sits_corner K L.copy _ _).mono (Order.Ideal.principal_le_iff.2 h.inside) le_rfl

theorem sub_le : Sits (g + m • s) (principal (L.sub K σ R)) (principal (part K fun n => L.hom σ (c₁.hom (π n)))) :=
  Sits.trans ((L.excess_principal_sub_le_sum K σ (source_add s g) ..).trans (sum_nonpos fun _ _ => Sits.of_le (Order.Ideal.principal_le_iff.2 h.inside))) (L.sub_part K σ _ g).1

theorem le_sub (p : IsProj π) : Sits (g + m • s) (principal ((part K fun n => L.hom σ (c₁.hom (π n))) ⊓ K.rel E')) (principal (L.sub K σ R)) := by
  refine ((L.isProj_hom (p.copy c₁) σ).rel K _).trans (.trans ?_ ((L.excess_principal_sub_le_sum K σ (source_add s g) ..).trans
    (sum_nonpos fun _ _ => Sits.of_le (Order.Ideal.principal_le_iff.2 h.base))))
  obtain ⟨t, -, rfl⟩ := h.has.exists_add (e := F.first.i.by K.e) (Pi.single_le_single.2 K.e_le)
  rw [principal_sups, add_right_comm]
  refine (excess_finsetSup_le_sum₂ ..).trans (sum_nonpos fun l _ => ?_)
  have := (excess_map_le₂ (f := K.endo E' l) rfl ..).trans (L.sub_part K σ (fun n => c₁.hom (π n)) t).2
  rw [Endo.map_principal, Endo.map_principal] at this
  exact Sits.mono this le_rfl (Order.Ideal.principal_le_iff.2 (L.push_sub K σ l (proj fun n => L.copy.hom (c₁.hom (π n)))))

variable [fits : ∀ E, Δ.Fits (K.family E)] (lin : IsLinear K Δ) (z : s .slow = 0)
include lin z

theorem image : Agree (g + m • s) (L.image K σ fun _ => principal R ⊔ (K.family E').bot) (principal (L.sub K σ R) ⊔ (K.family E').bot) :=
  L.image_sub σ (source_add s g) lin z (fun _ => h.has.add _) fun _ => h.corner _

theorem exists_def : ∃ J, (K.family E').Def (g + m • s) J ∧ Agree (g + m • s) (principal (L.sub K σ R) ⊔ (K.family E').bot) J := by
  choose _ D copies _ agree using fun i : Fin m => ((source_up s g i).symm ▸ h.follows.add _ : Follows _ (source s g i + m • s) _ _).first
  exact ⟨_, L.def_image σ (source_add s g) z (h.has.add _) (fun _ => h.has.add _) (copies · |>.2), (h.image σ lin z).symm.trans (L.agree_image K σ (source_add s g) agree)⟩

theorem span (x : e .round = 0) (y : e .rest = 0) :
    Agree (g + m • s + e) (principal (L.sub K σ R) ⊔ (K.family E').bot) ((K.family E').span e (principal (L.sub K σ R) ⊔ (K.family E').bot)) := by
  refine .trans ?_ ((L.span_image σ (source_add s g) lin z (fun _ => h.has.add _) (fun _ => le_sup_right) (fun _ => (h.corner _).sup (.of_le le_rfl)) e).symm.trans
    (((h.image σ lin z).span e).sup (.refl _)))
  rw [add_right_comm]
  refine ((h.add e).image σ lin z).symm.trans (L.agree_image K σ (source_add s _) fun i => ?_)
  rw [source_up, add_right_comm]; exact (h.add _).follows.spans (h.add _).isModule x y

theorem mono (k : IsCopy K (c₁.trans L.copy) π g N' R') (l : ∀ t, Sits (g + t) (principal N) (principal N')) :
    Sits (g + m • s) (principal (L.sub K σ R) ⊔ (K.family E').bot) (principal (L.sub K σ R') ⊔ (K.family E').bot) :=
  (h.image σ lin z).2.trans <| .trans (L.sits_image K σ (source_add s g) fun i =>
    let ⟨_, _, a, b, c⟩ := h.follows ((i.rev.1 + 1 + m) • s)
    let ⟨_, _, x, y, w⟩ := k.follows ((i.rev.1 + 1 + m) • s)
    (source_up s g i).symm ▸ c.1.trans ((a.sits_of x (b.2.trans ((l _).trans y.1))).trans w.2)) (k.image σ lin z).1

end IsCopy

end FormsAsCovers.Summit.Products.First
