import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.TripodRigidity
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.CrossingRule

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Set
variable {τ : Scale} {L : Lin} [World L] {ε η δ : ℝ} {S S' : Set Site} (W : AllFields τ L) (Θ : Integers.Theta L)

structure Tower where
  width : Posn → Width τ
  [linear (ξ) : (width ξ).Linear]
  scale (ξ) : (width ξ).scale = Real.exp ξ.1
  legs (ξ) : Legs W (width ξ)
  sites : Set Site
  sites_legs (ξ) : (legs ξ).sites = sites
  crosses : ∀ v ∈ whole, Crosses Θ fun ξ => (legs ξ).steps v

attribute [instance] Tower.linear

open Classical in
abbrev threePoints : Finset (Option Fld) := {none, some 0, some 1}

def known (S : Set Site) : Set (L.Sub Unit) := {A | Θ.field A ∧ On S A}

def Steady (S : Set Site) (ε : ℝ) (X : L.Sub Unit) : Prop := ∀ ⦃U : (L.Map Unit Unit)ˣ⦄, (On Sᶜ).HasMap U.1 → dist (back U X) X ≤ ε

structure IsModel (S : Set Site) (δ : ℝ) (A : Option Fld → ℝ → L.Sub Unit) : Prop where
  countable : S.Countable
  mem (b t) : A b t ∈ known Θ S
  fits {M : Width τ} [M.Linear] (F : Frame W M) {T : Set Site} {ξ : Posn} : M.scale = Real.exp ξ.1 → T.Infinite → [S, F.sites, T].Pairwise Disjoint →
    ∃ U : (L.Map Unit Unit)ˣ, (On (S ∪ F.sites ∪ T)).HasMap U.1 ∧ Fits W δ Θ threePoints A M F ξ U

variable {W Θ}

theorem known_mono (l : S ⊆ S') : known Θ S ⊆ known Θ S' := fun _ h => ⟨h.1, On.mono h.2 l⟩

theorem exists_room (c : S.Countable) : ∃ T : Set Site, T.Countable ∧ T.Infinite ∧ Disjoint S T := by
  obtain ⟨T, -, t, i⟩ := (infinite_univ (α := Site)).exists_subset_countable_infinite
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, t.image g, i.image g.injective.injOn, d⟩

theorem on_inv {U : (L.Map Unit Unit)ˣ} (h : (On S).HasMap U.1) : (On S).HasMap U⁻¹.1 := by
  refine (congrArg (On S).Mem (Lin.Sub.ext fun x => ?_)).mp (Class.comap (f := .pull Sum.swap) _ h)
  have e y : U.1 (U⁻¹.1 y) = y := by rw [← Lin.Map.mul_apply]; simp
  simp only [Lin.Sub.mem_comap, Lin.Map.mem_graph]
  rw [← (bijective_unit U).1.eq_iff (a := U⁻¹.1 _), e, eq_comm]; simp [Function.comp_def]

theorem Poly.back {f} (p : Poly (known Θ S) f) {U : (L.Map Unit Unit)ˣ} (u : (On Sᶜ).HasMap U.1) (ξ X) : back U (f (Θ.tr ξ ·) X) = f (Θ.tr ξ ·) fun v => back U (X v) :=
  p.map _ (fun _ m => back_eq u (Θ.on_tr ξ m.1 m.2) disjoint_compl_left) X

namespace Tower
variable (P : Tower W Θ) {X : Posn → L.Sub Unit}

abbrev value (f : (L.Sub Unit → L.Sub Unit) → (Var → L.Sub Unit) → L.Sub Unit) (ξ : Posn) := f (Θ.tr ξ ·) (P.legs ξ).steps

inductive Good (ε : ℝ) : (Posn → L.Sub Unit) → Prop
  | mk {S : Set Site} {f} : S.Countable → Disjoint S P.sites → Poly (known Θ S) f → (∀ ξ, Steady S ε (P.value f ξ)) → Good ε (P.value f)

theorem exists_point (b) {t} (m : t ∈ Icc (0 : ℝ) 1) (e : 0 < ε) : ∀ᶠ δ in 𝓝 0, ∀ ⦃S A⦄, IsModel W Θ S δ A → Disjoint S P.sites →
    ∃ f, Poly (known Θ S) f ∧ (∀ ξ, Steady S ε (P.value f ξ)) ∧ ∀ (M : Width τ) [M.Linear] F (ξ : Posn) U, M.scale = Real.exp ξ.1 →
      Fits W δ Θ threePoints A M F ξ U → dist (step F b t) (back U (P.value f ξ)) ≤ ε := by
  obtain ⟨f, p, h⟩ := exists_rigid (W := W) b m (half_pos e)
  refine h.mono fun δ h S A a d => ?_
  replace h (M : Width τ) [M.Linear] F (ξ : Posn) U (s : M.scale = Real.exp ξ.1) (k : Fits W δ Θ threePoints A M F ξ U) :=
    h F (P.legs ξ) (U := U) (A := fun j => Θ.tr ξ (A j.1 j.2)) (s ▸ Real.exp_pos _) ((P.scale ξ).trans s.symm) a.1 (P.sites_legs ξ ▸ d)
      (fun _ => Θ.on_tr ξ (a.mem ..).1 (a.mem ..).2) fun _ m => k _ (by simpa using m.1) _ m.2
  refine ⟨fun B X => f (fun j => B (A j.1 j.2)) X, p.bind (fun _ _ => .const (a.mem ..)) fun _ => .var, fun ξ V v => ?_,
    fun M _ F ξ U s k => (h M F ξ U s k).trans (half_le_self e.le)⟩
  let F := (P.legs ξ).frame 0
  obtain ⟨T, -, i, r⟩ := exists_room (a.1.union F.finite.countable)
  obtain ⟨U, -, k⟩ := a.fits F (P.scale ξ) i (by simpa [d.mono_right (P.sites_legs ξ ▸ (P.legs ξ).subset 0), F] using r)
  have k' := h _ F ξ (V * U) (P.scale ξ) fun b m t l => by
    rw [seen, back_mul, back_eq v (Θ.on_tr ξ (a.mem ..).1 (a.mem ..).2) disjoint_compl_left]; exact k b m t l
  rw [← dist_back (U := U), ← back_mul]
  exact (dist_triangle_left ..).trans ((add_le_add k' (h _ F ξ U (P.scale ξ) k)).trans_eq (add_halves ε))

namespace Good
variable {P} (h : P.Good ε X)
include h

theorem crosses [Sheaves L] : Crosses Θ X := by
  obtain ⟨-, -, p, -⟩ := h
  induction p with
  | bot => exact .const (Class.bot _)
  | top => exact .const (Class.top _)
  | const m => exact .of_mem m.1
  | var m => exact P.crosses _ m
  | sup _ _ a b => exact a.sup b
  | inf _ _ a b => exact a.inf b

theorem dist_le (e : 0 < η) : ∀ᶠ ξ in uniformity Posn, dist (X ξ.1) (X ξ.2) ≤ η + ε := by
  obtain ⟨c, d, p, steady⟩ := h
  obtain ⟨u, sub, w, sub', fin, fin', cont⟩ := p.dist_le
  obtain ⟨δ, pos, one, cont⟩ := ((eventually_le_nhds one_pos).and (cont _ e)).exists_gt
  obtain ⟨r, o, near⟩ := Metric.continuousAt_iff.1 (Real.continuous_exp.continuousAt (x := 0)) (δ / 24) (by positivity)
  filter_upwards [Metric.dist_mem_uniformity o, fin.eventually_all.2 fun _ m => Θ.uniformContinuous_tr (sub m).1 (Metric.dist_mem_uniformity pos)] with ξ l k
  obtain ⟨U, u, h⟩ := (P.legs ξ.1).exists_unit (P.legs ξ.2) c (P.sites_legs _ ▸ d) (P.sites_legs _ ▸ d) (P.scale _ ▸ Real.exp_pos _) ⟨pos, one⟩
    (by simpa [P.scale, Real.exp_sub, Real.dist_eq] using (@near (ξ.1.1 - ξ.2.1) (by simpa [Real.dist_eq] using (max_lt_iff.1 l).1)).le) sub' fin'
  exact (dist_triangle ..).trans (add_le_add ((congrArg _ (p.back u ..)).trans_le (cont (fun c m => le_of_lt (k c m)) h)) (steady ξ.2 u))

variable (models : ∀ δ > 0, ∃ (A : Option Fld → ℝ → L.Sub Unit) (S : Set Site), ∀ g : Equiv.Perm Site, IsModel W Θ (g '' S) δ fun b t => perm g (A b t))
include models

theorem improve (e : 0 < η) : ∃ Y, P.Good η Y ∧ ∀ ξ, dist (X ξ) (Y ξ) ≤ ε + η := by
  obtain @⟨S, f, c, d, p, steady⟩ := h
  obtain ⟨u, -, w, sub, -, fin, cont⟩ := p.dist_le
  obtain ⟨γ, pos, cont⟩ := (cont _ e).exists_gt
  obtain ⟨δ, o, h⟩ := (fin.eventually_all.2 fun v m => P.exists_point v.2.1 (sub m).1 pos).exists_gt
  obtain ⟨A, R, a⟩ := models δ o
  have r : R.Countable := by simpa using (a 1).1
  obtain ⟨T, t, inf, room⟩ := exists_room r
  obtain ⟨g, copies, fresh⟩ := exists_copies ℕ countable_empty (r.union t) (c.union (P.sites_legs 0 ▸ (P.legs 0).countable)) (by simp)
  simp only [image_union, disjoint_union_left, disjoint_union_right, forall_and] at fresh
  obtain ⟨⟨d₁, d₂⟩, d₃, d₄⟩ := fresh
  choose! x poly still near using fun v m => h v m (a (g v.1)) (d₂ _).symm
  have le i : g i '' R ⊆ S ∪ ⋃ i, g i '' R := subset_union_of_subset_right (subset_iUnion (g · '' R) i) _
  replace p' : Poly (known Θ (S ∪ ⋃ i, g i '' R)) f := p.bind (fun _ m => .const (known_mono subset_union_left m)) fun _ => .var
  classical
  refine ⟨_, .mk (c.union (countable_iUnion fun i => r.image (g i))) (d.union_left (disjoint_iUnion_left.2 fun i => (d₂ i).symm))
    (p'.bind (x := fun v => if v ∈ w then x v else fun _ _ => ⊥) (fun _ => .const) fun v _ => ?_) fun ξ U u => ?_, fun ξ => ?_⟩
  · split_ifs with m; exacts [(poly v m).bind (fun _ m => .const (known_mono (le _) m)) fun _ => .var, .bot]
  · exact (congrArg (dist · _) (p'.back u ..)).trans_le (cont (by simp [pos.le]) fun v m => by simpa [m] using still v m ξ (On.mono u (compl_subset_compl.2 (le _))))
  have s i := P.sites_legs ξ ▸ (P.legs ξ).subset i
  replace d₂ i j := (d₂ j).mono_left (s i); replace d₄ i j := (d₄ j).mono_left (s i)
  choose U on fits using fun i => (a (g i)).fits ((P.legs ξ).frame i) (P.scale ξ) (inf.image (g i).injective.injOn)
    (by simp [(d₂ ..).symm, d₄, disjoint_image_of_injective (g i).injective room])
  obtain ⟨k, bound⟩ := (fin.image Prod.fst).bddAbove
  obtain ⟨V, v, eq⟩ := exists_prod (S := S) (fun i j n => by
    simpa [image_union, d₂, (d₂ ..).symm, d₄, (d₄ ..).symm, (P.legs ξ).apart n] using copies.pairwise n) (fun i => on_inv (on i))
    (fun i => by simp [d₁, d₃, d.mono_right (s i)]) (k + 1)
  refine (dist_triangle_left ..).trans (add_le_add (steady ξ v) ((congrArg (dist · _) (p.back v ..)).trans_le (cont (by simp [pos.le]) fun v m => ?_)))
  rw [eq v.1 (Nat.lt_succ_of_le (bound ⟨v, m, rfl⟩)) ((P.legs ξ).steps v) (On.inl (On.inr (on_step ..))), ← dist_back (U := U v.1), ← back_mul, inv_mul_cancel]
  convert near v m _ _ ξ _ (P.scale ξ) (fits v.1) using 2
  · ext; simp [back_apply, Legs.steps]
  · simp [m]

theorem exists_mem [Sheaves L] [Places L] [HasCopies L] (O : Θ.Over) (e : 0 < ε) : ∃ A, Θ.field A ∧ ∀ ξ, dist (X ξ) (Θ.tr ξ A) ≤ 3 * ε := by
  choose! next good near using fun (n : ℕ) X (h : P.Good (ε / 2 ^ n) X) => h.improve models (η := ε / 2 ^ (n + 1)) (by positivity)
  let Y (n : ℕ) : Posn → L.Sub Unit := n.rec X next
  replace good (n) : P.Good (ε / 2 ^ n) (Y n) := n.rec (by simpa [Y]) fun n => good n _
  replace near ξ n : dist (Y n ξ) (Y (n + 1) ξ) ≤ 3 * ε / 2 / 2 ^ n := (near n _ (good n) ξ).trans_eq (by ring)
  choose Z lim using fun ξ => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (f := (Y · ξ)) (near ξ))
  replace near ξ := dist_le_of_le_geometric_two_of_tendsto (f := (Y · ξ)) (near ξ) (lim ξ)
  have key {η} (o : 0 < η) : ∃ δ < η, ∃ Y, P.Good δ Y ∧ ∀ ξ, dist (Y ξ) (Z ξ) ≤ 3 * δ :=
    let ⟨n, l⟩ := (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop ε).eventually_lt_const o).exists
    ⟨_, l, _, good n, fun ξ => (near ξ n).trans_eq (by ring)⟩
  have c : Crosses Θ Z := .of_near fun η o => let ⟨δ, l, Y, g, d⟩ := key (div_pos o three_pos); ⟨Y, g.crosses, fun ξ => by linarith [d ξ]⟩
  refine (c.mem O (Metric.uniformity_basis_dist.tendsto_right_iff.2 fun η o => ?_)).imp fun A => .imp_right fun k ξ => by simpa [k, Y] using near ξ 0
  replace o : 0 < η / 8 := by positivity
  obtain ⟨δ, l, Y, g, d⟩ := key o
  exact (g.dist_le o).mono fun ξ k => show dist (Z ξ.1) (Z ξ.2) < η by linarith [d ξ.1, d ξ.2, dist_triangle4_left (Y ξ.1) (Y ξ.2) (Z ξ.1) (Z ξ.2)]

end Good
end Tower
end RankTwoForms.Integers.Pascal.Intrinsic
