import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.FirstSlices.GlobalMinimisation

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Order.Ideal Products.Lat Products.Lat.Stage

variable {P ι : Type} [Divisors P] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E E' : Stage F} (K : Rounding F.first) {Δ : Deform F}
  {g e s : Point} {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {π : ∀ n, Shifted (E.M n) 0} {u τ : ℝ} {σ : Bool} {k : Fin m}

abbrev sharp (f : ∀ n, Shifted (E.M n) (F.deg e n)) : (K.on E).Endo e := Endo.pow K.toMult ⟨_, F.near_deg e, f⟩

theorem excess_comap_le₃ {f : E.Endo e} (h : f.shift = F.deg e) (g I J) : exc g (f.comap I) (f.comap J) ≤ exc (g + e) I J :=
  (Endo.endo_excess_map_eq_comap h ..).ge.trans (excess_mono₂ (f.gc.l_u_le I) le_rfl _)

theorem excess_map_le₂ {f : E.Endo e} (h : f.shift = F.deg e) (g I J) : exc (g + e) (f.map I) (f.map J) ≤ exc g I J :=
  (Endo.endo_excess_map_eq_comap h ..).trans_le (excess_mono₂ le_rfl (f.gc.le_u_l J) _)

theorem inf_map_le (f : E.Endo e) {B I : E.Part} (h : B ≤ I) (T) : I ⊓ (f.map T ⊔ B) ≤ f.map (T ⊓ f.comap I) ⊔ B := by
  rintro N ⟨i, A', ⟨A, a, x⟩, R, r, y⟩
  refine ⟨_, Union.mem_image _ (x := A ⊓ f.pull (N ⊔ R)) ⟨T.lower inf_le_left a, _, sup_mem i (h r), inf_le_right⟩, R, r, fun n b v m => ?_⟩
  obtain ⟨_, p, w, q, rfl⟩ := Submodule.mem_sup.1 (y n b m)
  obtain ⟨t, k, rfl⟩ := x n b p
  exact Submodule.add_mem_sup ⟨t, ⟨k, ((f.u n).comap_apply (sub_add_cancel ..) _).ge ((Submodule.add_mem_iff_left _ (Submodule.mem_sup_right q)).1 (Submodule.mem_sup_left m))⟩, rfl⟩ q

section

variable {𝒟 : Family E} {I J T : E.Part} {t : Point}

theorem sits_span_comap (f : E.Endo e) (h : 𝒟.bot ≤ I) (l : 𝒟.bot ≤ T) (onto : Sits (g + e) I (f.map T ⊔ 𝒟.bot))
    (into : ∀ I J, I ≤ T → J ≤ T → 𝒟.bot ≤ J → exc (g + t) I J ≤ exc (g + t + e) (f.map I) (f.map J ⊔ 𝒟.bot)) :
    Sits (g + t) (T ⊓ f.comap (𝒟.span t I)) (𝒟.span t (T ⊓ f.comap I)) := by
  have := sits_span (𝒟 := 𝒟) (((Sits.of_le le_rfl).inf onto).mono (inf_idem I).ge (inf_map_le f h T)) t
  rw [span_sup_bot, add_right_comm] at this
  exact (into _ _ inf_le_left (sup_le ((span_le ..).trans inf_le_left) l) le_sup_right).trans
    (this.mono (f.gc.l_le inf_le_right) (sup_le_sup_right ((f.map_span ..).ge.trans (f.gc.monotone_l le_sup_left)) _))

theorem span_comap_le (fine : 𝒟.IsFine) {f : E.Endo e} (op : 𝒟.Op f) (l : 𝒟.bot ≤ T) : 𝒟.span t (T ⊓ f.comap I) ≤ T ⊓ f.comap (𝒟.span t I) :=
  sup_le (le_inf ((span_le ..).trans inf_le_left) (f.gc.le_u ((f.map_span ..).trans_le (le_sup_of_le_left (span_mono t (f.gc.l_le inf_le_right))))))
    (le_inf l (f.gc.le_u (le_sup_of_le_right (fine.map_bot op))))

theorem agree_span_map (fine : 𝒟.IsFine) {f : E.Endo e} (op : 𝒟.Op f) (s : f.shift = F.deg e) (h : Agree g (𝒟.span t I) J) :
    Agree (g + e) (𝒟.span t (f.map I ⊔ 𝒟.bot)) (f.map J ⊔ 𝒟.bot) := by
  refine .trans (.of_eq ?_) (.sup ⟨(excess_map_le₂ s ..).trans h.1, (excess_map_le₂ s ..).trans h.2⟩ (.refl _))
  rw [span_sup_bot, fine.span_map op]

end

theorem part_eq (π : ∀ n, Shifted (E.M n) 0) : part K π = (summand π).pow K.toMult :=
  (((proj π).pow_push (m := K.toMult) ⊤).trans (congrArg _ (Sub.pow_top _))).symm

theorem sits_pow {N A : E.Sub} (h : ∀ n, (N n).1 (F.deg g n) ≤ (A n).1 _) : Sits g (principal (N.pow K.toMult)) (principal (A.pow K.toMult)) :=
  sits_of_rows fun n _ v j i => h n (v j i)

theorem map_crown (f : E.Endo e) (π) :
    (f.pow K.toMult).map (crown K π) ⊔ (K.family E).bot = principal ((f.push (summand π)).pow K.toMult) ⊔ (K.family E).bot := by
  rw [crown, (f.pow K.toMult).gc.l_sup, sup_assoc, sup_of_le_right ((fine K E).map_bot (op K f)), part_eq, Endo.map_principal, Endo.pow_push]

variable (L : Lift s m C ν E E') {I J : (K.on E').Part}

namespace Lift

theorem isProj_hom (h : IsProj π) (σ) : IsProj fun n => L.hom σ (π n) := fun n a c v => by
  simpa using congr($(L.hom_comp (σ := σ) (b := fun _ : Unit => a) (fun _ => π n) (fun _ => π n) (π n) c c (add_zero a) (fun _ => ⟨c, add_zero a, add_zero a⟩)
    fun D k => (Fintype.sum_unique _).trans (LinearMap.ext (h n (a + D) (Divisors.add_mem c k)))) v)

theorem map_twin {n} {a b : Deg H} (c : IsConvex a.1) (e : a + F.deg (m • s) n = b) : ((summand L.twin n).1 a).map ((L.up n).app a b) = (summand (corner L.copy) n).1 b := by
  have k : IsConvex b.1 := e ▸ Divisors.add_mem c (F.convex_deg ..)
  rw [summand_apply (corner _), corner, hom_app _ _ k k (add_zero b), show (Shifted.central (E.M n) 0 1).app b b = .id from congrArg ModuleCat.Hom.hom ((E.M n).act_one b)]
  exact SetLike.coe_injective (L.bij c e).image_eq

theorem agree_twin (g) : Agree (g + m • s) ((sharp K L.up).map (crown K L.twin) ⊔ (K.family E').bot) (crown K (corner L.copy)) := by
  have this n := ((L.up n).map_apply (F.deg_add g _ n).symm (summand L.twin n)).trans (L.map_twin (F.convex_deg g n) (F.deg_add ..).symm)
  rw [map_crown, crown, part_eq]; exact .sup ⟨sits_pow K (this · |>.le), sits_pow K (this · |>.ge)⟩ (.refl _)

theorem breadth_twin (n) (a : Deg H) (c : IsConvex a.1) : breadth L.twin n a = breadth (corner L.copy) n (a + F.deg (m • s) n) := by
  rw [breadth, breadth, ← summand_apply, ← summand_apply, ← L.map_twin c rfl, relLength_map_left, ← relLength_self_inf _ (Submodule.comap ..)]
  exact congr(xs _ $((LinearMap.disjoint_ker_iff_injOn.2 (L.bij (n := n) c rfl).injOn).eq_bot.symm) / _)

def pull (σ : Bool) (k : Fin m) (I : (K.on E').Part) : (K.on E').Part := (sharp K (L.cover σ k)).map (crown K L.twin ⊓ (sharp K L.up).comap I) ⊔ (K.family E').bot

theorem excess_pull_le₂ (σ k g I J) : exc (g + k.1 • s) (L.pull K σ k I) (L.pull K σ k J) ≤ exc (g + m • s) I J := by
  refine (excess_sup_sup_le₂ ..).trans ((add_le_add ((excess_map_le₂ rfl ..).trans (excess_inf_inf_le₂ ..)) le_rfl).trans ?_)
  rw [excess_self₂, excess_self₂, zero_add, add_zero]; exact excess_comap_le₃ rfl ..

variable {K}

theorem def_pull (z : s .slow = 0) (has : (K.family E').Has g) (h : (K.family E').Def (g + m • s) I) (σ k) : (K.family E').Def (g + k.1 • s) (L.pull K σ k I) :=
  ((def_crown _ has).inf (.comap (by simp [z]) (op K _) has h)).map (by simp [z]) (op K _)

variable [fits : ∀ E, Δ.Fits (K.family E)] (lin : IsLinear K Δ) (z : s .slow = 0) (has : (K.family E').Has g)
include lin z has

theorem isLowInEveryCopy_pull (h : IsLowInEveryCopy K Δ (g + m • s) u I τ) (l : Sits (g + m • s) I (crown K (corner L.copy))) (σ k) : IsLowInEveryCopy K Δ (g + k.1 • s) u (L.pull K σ k I) τ :=
  (h.back lin has L.isProj (isLike_corner _).1 (f := ⟨_, F.near_deg _, L.up⟩) rfl (by simp [z]) l (L.agree_twin K g) L.breadth_twin).map _ (by simp [z])

theorem excess_map_up_eq (a : I ≤ crown K L.twin) (b : J ≤ crown K L.twin) (l : (K.family E').bot ≤ J) :
    exc g I J ≤ exc (g + m • s) ((sharp K L.up).map I) ((sharp K L.up).map J ⊔ (K.family E').bot) := by
  have eq u := lin.eq K L.isProj (isLike_corner L.copy).1 has (has.add (m • s)) 
    (fun n D c => by rw [L.breadth_twin n _ (convex_add g n c), F.deg_add, add_right_comm]) u (by simp [z])
  simp only [whole_eq, ← (L.agree_twin K g).exc (.refl _), excess_sup_self₂] at eq
  have base := (fine K E').map_bot (op K ⟨_, F.near_deg _, L.up⟩)
  have le I J : exc (g + m • s) ((sharp K L.up).map I ⊔ (K.family E').bot) ((sharp K L.up).map J ⊔ (K.family E').bot) ≤ exc g I J :=
    (excess_sup_sup_le₂ ..).trans (by rw [excess_self₂, add_zero]; exact excess_map_le₂ rfl ..)
  have mono {I J} (h : I ≤ J) := Sits.of_le (g := g + m • s) (sup_le_sup_right ((sharp K L.up).gc.monotone_l h) (K.family E').bot)
  have x := excess_add_of_chain (mono l) (mono b)
  have y := le J (K.family E').bot
  rw [excess_add_of_chain (mono (le_sup_right (a := I))) (mono (sup_le a b))] at x
  rw [sup_of_le_right base] at x y
  rw [← excess_sup_self₂ g, ← excess_sup_self₂ (g + m • s), ← sup_assoc, ← (Endo.gc _).l_sup]
  rw [excess_sup_self₂] at x
  linarith [eq 0, eq 1, le (crown K L.twin) (I ⊔ J), excess_add_of_chain (g := g) (.of_le l) (.of_le b), excess_add_of_chain (g := g) (.of_le le_sup_right) (.of_le (sup_le a b))]

theorem span_back (h : (K.family E').bot ≤ I) (l : Sits (g + m • s) I (crown K (corner L.copy))) (e) :
    Sits (g + e) (crown K L.twin ⊓ (sharp K L.up).comap ((K.family E').span e I)) ((K.family E').span e (crown K L.twin ⊓ (sharp K L.up).comap I)) :=
  sits_span_comap _ h le_sup_right (l.trans (L.agree_twin K g).2) fun _ _ => L.excess_map_up_eq lin z (has.add e)

theorem span_pull (h : (K.family E').bot ≤ I) (l : Sits (g + m • s) I (crown K (corner L.copy))) (σ k e) :
    Agree (g + k.1 • s + e) ((K.family E').span e (L.pull K σ k I)) (L.pull K σ k ((K.family E').span e I)) := by
  rw [add_right_comm]
  exact agree_span_map (fine K E') (op K _) rfl ⟨.of_le (span_comap_le (fine K E') (op K _) le_sup_right), L.span_back lin z has h l e⟩

end Lift

end FormsAsCovers.Summit.Products.First
