import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RowBounds

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union Tests.Filtration
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {e e' g : Point} {W : Stage F} {I J I' J' : W.Part} {η : ℝ}

namespace Stage

namespace Sub

variable (g) (N A : W.Sub)

theorem tendsto_size : Tendsto (term (F.deg g) N ⊥) F.𝒰 (𝓝 (N.size g)) := by
  obtain ⟨C, h⟩ := W.bounded (F.below_deg g)
  obtain ⟨x, -, k⟩ := (isCompact_Icc (a := 0) (b := C)).ultrafilter_le_nhds' (F.𝒰.map (term (F.deg g) N ⊥)) (h.mono fun _ l => ⟨term_nonneg .., l ..⟩)
  exact tendsto_nhds_limUnder ⟨x, k⟩

theorem size_mono : Monotone (size (E := W) · g) := fun _ _ h => le_of_tendsto_of_tendsto' (tendsto_size ..) (tendsto_size ..) (term_mono h le_rfl _)

@[simp] theorem size_bot : size (⊥ : W.Sub) g = 0 :=
  tendsto_nhds_unique (tendsto_size ..) (tendsto_const_nhds.congr fun n => by simp [term])

@[simp] theorem size_principal : Part.size (.principal N) g = N.size g := value_principal (size_mono g) N

end Sub

theorem term_sub (a) (N A : W.Sub) : term a N A = term a (N ⊔ A) ⊥ - term a A ⊥ := funext fun _ => (congrArg (· / _) (excess_eq_sup_bot_sub_bot ..)).trans (sub_div ..)

theorem term_sub' (a) (N A : W.Sub) : term a N A = term a N ⊥ - term a (N ⊓ A) ⊥ := funext fun _ => (congrArg (· / _) (relLength_eq_sub_inf ..)).trans (sub_div ..)

theorem principal_sup (N A : W.Sub) : (.principal (N ⊔ A) : W.Part) = .principal N ⊔ .principal A :=
  eq_of_forall_ge_iff fun _ => by simp

theorem principal_inf (N A : W.Sub) : (.principal (N ⊓ A) : W.Part) = .principal N ⊓ .principal A := SetLike.ext fun _ => le_inf_iff (α := W.Sub)

theorem excess_principal (g) (N A : W.Sub) : exc g (.principal N) (.principal A) = (N ⊔ A).size g - A.size g := by simp [exc, ← principal_sup]

theorem tendsto_excess₂ (g) (N A : W.Sub) : Tendsto (term (F.deg g) N A) F.𝒰 (𝓝 (exc g (.principal N) (.principal A))) := by
  rw [term_sub, excess_principal]; exact (Sub.tendsto_size ..).sub (Sub.tendsto_size ..)

section

variable {α : Type*} {l : Filter α} {f f' : α → W.Sub}

theorem large_size (h : Tendsto f l (large I)) (g) : Tendsto (fun x => (f x).size g) l (𝓝 (I.size g)) := (tendsto_value (Sub.size_mono g) I).comp h

theorem tendsto_excess_large (h : Tendsto f l (large I)) (k : Tendsto f' l (large J)) (g) : Tendsto (fun x => exc g (.principal (f x)) (.principal (f' x))) l (𝓝 (exc g I J)) := by
  simp only [excess_principal]; exact (large_size (tendsto_sup h k) g).sub (large_size k g)

end

theorem size_mono (g) : Monotone (Part.size (E := W) · g) := value_mono (Sub.size_mono g)

theorem excess_eq_size_sub_size_inf (g) (I J : W.Part) : exc g I J = I.size g - Part.size (I ⊓ J) g :=
  tendsto_nhds_unique (l := large I ×ˢ large J) (tendsto_excess_large tendsto_fst tendsto_snd g) <|
    ((large_size tendsto_fst g).sub (large_size (Union.tendsto_inf tendsto_fst tendsto_snd) g)).congr fun x =>
      tendsto_nhds_unique ((Sub.tendsto_size ..).sub (Sub.tendsto_size ..)) (term_sub' _ x.1 x.2 ▸ tendsto_excess₂ g x.1 x.2 :)

theorem size_mod (g) (I J : W.Part) : Part.size (I ⊔ J) g + Part.size (I ⊓ J) g = I.size g + J.size g := by linarith [excess_eq_size_sub_size_inf g I J, exc.eq_1 g I J]

theorem excess_nonneg₃ (g) (I J : W.Part) : 0 ≤ exc g I J := sub_nonneg.2 (size_mono g le_sup_right)

theorem excess_eq_size_sub_size_of_le (h : J ≤ I) (g) : exc g I J = I.size g - J.size g := by rw [exc, sup_of_le_left h]

theorem excess_eq_zero_of_le (h : I ≤ J) (g) : exc g I J = 0 := by rw [exc, sup_of_le_right h, sub_self]

@[simp] theorem excess_self₂ (g) (I : W.Part) : exc g I I = 0 := excess_eq_zero_of_le le_rfl g

@[simp] theorem excess_sup_self₂ (g) (I J : W.Part) : exc g (I ⊔ J) J = exc g I J := by simp [exc]

theorem excess_mono₂ (h : I ≤ I') (k : J' ≤ J) (g) : exc g I J ≤ exc g I' J' :=
  (sub_le_sub_right (size_mono g (sup_le_sup_right h J)) _).trans <| (excess_eq_size_sub_size_inf ..).trans_le <|
    (sub_le_sub_left (size_mono g (inf_le_inf_left I' k)) _).trans_eq (excess_eq_size_sub_size_inf ..).symm

theorem excess_sup_left₂ (g) (I I' J : W.Part) : exc g (I ⊔ I') J = exc g I (I' ⊔ J) + exc g I' J := by simp [exc, sup_assoc]

theorem excess_inf_right₂ (g) (I J J' : W.Part) : exc g I (J ⊓ J') = exc g I J + exc g (I ⊓ J) J' := by simp [excess_eq_size_sub_size_inf, inf_assoc]

theorem excess_sup_left_le (g) (I I' J : W.Part) : exc g (I ⊔ I') J ≤ exc g I J + exc g I' J := by
  rw [excess_sup_left₂]; exact add_le_add (excess_mono₂ le_rfl le_sup_right g) le_rfl

theorem excess_inf_right_le₂ (g) (I J J' : W.Part) : exc g I (J ⊓ J') ≤ exc g I J + exc g I J' := by
  rw [excess_inf_right₂]; exact add_le_add le_rfl (excess_mono₂ inf_le_left le_rfl g)

theorem excess_triangle₃ (g) (I I' J : W.Part) : exc g I J ≤ exc g I I' + exc g I' J :=
  by linarith [excess_mono₂ (le_sup_left (a := I) (b := I')) (le_refl J) g, excess_sup_left₂ g I I' J, excess_mono₂ (le_refl I) (le_sup_left (a := I') (b := J)) g]

theorem excess_sup_sup_le₂ (g) (I I' J J' : W.Part) : exc g (I ⊔ I') (J ⊔ J') ≤ exc g I J + exc g I' J' :=
  (excess_sup_left_le g I I' (J ⊔ J')).trans (add_le_add (excess_mono₂ (le_refl I) (le_sup_left (a := J) (b := J')) g) (excess_mono₂ (le_refl I') (le_sup_right (a := J) (b := J')) g))

theorem excess_inf_inf_le₂ (g) (I I' J J' : W.Part) : exc g (I ⊓ I') (J ⊓ J') ≤ exc g I J + exc g I' J' :=
  (excess_inf_right_le₂ g (I ⊓ I') J J').trans (add_le_add (excess_mono₂ (inf_le_left (a := I) (b := I')) (le_refl J) g) (excess_mono₂ (inf_le_right (a := I) (b := I')) (le_refl J') g))

theorem size_sub (g) (I J : W.Part) : I.size g - J.size g = exc g I J - exc g J I := by simp [exc, sup_comm]

theorem excess_finsetSup_le_sum₂ {κ : Type*} (s : Finset κ) (g) (I : κ → W.Part) (J) : exc g (s.sup I) J ≤ ∑ k ∈ s, exc g (I k) J := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero_of_le bot_le g).le
  | cons _ _ _ h => rw [Finset.sup_cons, Finset.sum_cons]; exact (excess_sup_left_le ..).trans (add_le_add le_rfl h)

theorem eventually_excess_lt₂ (g) (I : W.Part) (p : 0 < η) : ∀ᶠ N in large I, exc g I (.principal N) < η :=
  (((large_size tendsto_id g).const_sub (I.size g)).eventually_lt_const (by simpa)).mp
    ((eventually_mem I).mono fun _ m => by simp [excess_eq_size_sub_size_of_le (Order.Ideal.principal_le_iff.2 m)])

theorem exists_finsetSup {κ : Type*} (g) (I : κ → W.Part) (p : 0 < η) : ∃ s : Finset κ, exc g (⨆ k, I k) (s.sup I) ≤ η := by
  classical
  cases isEmpty_or_nonempty κ
  · exact ⟨∅, by simp [iSup_of_empty, p.le]⟩
  have k := (frequently_iSup (I := I) (p := fun N => ∃ s : Finset κ, N ∈ s.sup I)
    (fun ⟨s, a⟩ ⟨t, b⟩ => ⟨s ∪ t, Order.Ideal.sup_mem (Finset.sup_mono (f := I) Finset.subset_union_left a) (Finset.sup_mono (f := I) Finset.subset_union_right b)⟩) fun k => (eventually_mem _).frequently.mono fun _ m => ⟨{k}, by simpa⟩)
  obtain ⟨N, l, s, m⟩ := ((eventually_excess_lt₂ g (⨆ k, I k) p).and_frequently k).exists
  exact ⟨s, (excess_mono₂ (le_refl (⨆ k, I k)) (Order.Ideal.principal_le_iff.2 m) g).trans l.le⟩

def Sits (g : Point) (I J : W.Part) : Prop := exc g I J ≤ 0

namespace Sits

theorem eq (h : Sits g I J) : exc g I J = 0 := le_antisymm h (excess_nonneg₃ ..)

theorem of_le (h : I ≤ J) : Sits g I J := (excess_eq_zero_of_le h g).le

theorem trans (h : Sits g I I') (k : Sits g I' J) : Sits g I J := (excess_triangle₃ ..).trans (add_nonpos h k)

theorem mono (h : Sits g I J) (a : I' ≤ I) (b : J ≤ J') : Sits g I' J' := (excess_mono₂ a b g).trans h

theorem sup_le (h : Sits g I J) (k : Sits g I' J) : Sits g (I ⊔ I') J := (excess_sup_left_le ..).trans (add_nonpos h k)

theorem sup (h : Sits g I J) (k : Sits g I' J') : Sits g (I ⊔ I') (J ⊔ J') := (excess_sup_sup_le₂ ..).trans (add_nonpos h k)

theorem inf (h : Sits g I J) (k : Sits g I' J') : Sits g (I ⊓ I') (J ⊓ J') := (excess_inf_inf_le₂ ..).trans (add_nonpos h k)

theorem iSup_le {κ : Type*} {I : κ → W.Part} (h : ∀ k, Sits g (I k) J) : Sits g (⨆ k, I k) J := le_of_forall_pos_le_add fun _ p => by
  obtain ⟨s, l⟩ := exists_finsetSup g I p
  linarith [excess_triangle₃ g (⨆ k, I k) (s.sup I) J, excess_finsetSup_le_sum₂ s g I J, s.sum_nonpos fun k _ => h k]

theorem of_frequently (h : ∃ᶠ N in large I, Sits g (.principal N) J) : Sits g I J := le_of_forall_pos_le_add fun _ p => by
  obtain ⟨N, l, k⟩ := ((eventually_excess_lt₂ g I p).and_frequently h).exists
  linarith [excess_triangle₃ g I (.principal N) J, k.eq]

theorem excess_le_excess₂ (h : Sits g I I') (k : Sits g J' J) : exc g I J ≤ exc g I' J' := by linarith [excess_triangle₃ g I I' J, excess_triangle₃ g I' J' J, h.eq, k.eq]

theorem size_le (h : Sits g I J) : I.size g ≤ J.size g := by linarith [size_sub g I J, h.eq, excess_nonneg₃ g J I]

end Sits

theorem gap_nonneg (g) (I J : W.Part) : 0 ≤ gap g I J := add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)

theorem gap_comm (g) (I J : W.Part) : gap g I J = gap g J I := add_comm ..

theorem gap_eq_zero : gap g I J = 0 ↔ Sits g I J ∧ Sits g J I := by
  rw [gap, add_eq_zero_iff_of_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)]; exact and_congr ⟨Eq.le, Sits.eq⟩ ⟨Eq.le, Sits.eq⟩

theorem excess_congr_of_gap_eq_zero (h : gap g I I' = 0) (k : gap g J J' = 0) : exc g I J = exc g I' J' := by
  rw [gap_eq_zero] at h k; exact le_antisymm (h.1.excess_le_excess₂ k.2) (h.2.excess_le_excess₂ k.1)

namespace Endo

variable (u : W.Endo e) (v : W.Endo e')

theorem term_push (a) (N A : W.Sub) : term (a + u.shift) (u.push N) A = term a N (u.pull A) :=
  funext fun n => congrArg (· / _) ((congrArg (xs · _) ((u.u n).map_apply rfl _)).trans (relLength_map_left ..))

theorem map_principal (N) : u.map (.principal N) = .principal (u.push N) := image_principal ..

theorem comap_principal (N) : u.comap (.principal N) = .principal (u.pull N) := image_principal ..

theorem push_comp (N) : (u.comp v).push N = v.push (u.push N) := funext fun n => GradedSubmodules.ext fun b => by
  obtain ⟨a, rfl⟩ : ∃ a, a + u.shift n + v.shift n = b := ⟨b - v.shift n - u.shift n, by abel⟩
  refine (((u.comp v).u n).map_apply (add_assoc ..).symm _).trans ?_
  rw [push, Shifted.map_apply _ rfl, push, Shifted.map_apply _ rfl]; exact Submodule.map_comp ..

theorem map_comp (I) : (u.comp v).map I = v.map (u.map I) := by simp only [map, image_image]; congr; exact funext (u.push_comp v)

end Endo

namespace Scalar

variable (z : W.Scalar e)

theorem push_apply (N : W.Sub) {n a b} (h : a + F.deg e n = b) :
    (z.endo.push N n).1 b = ((N n).1 a).map ((W.M n).act a b ((W.Y n).all.of (F.deg e n) (z.1 n))).hom := Shifted.map_apply _ h _

theorem push_comm (u : W.Endo e') (N) : u.push (z.endo.push N) = z.endo.push (u.push N) := funext fun n => GradedSubmodules.ext fun b => by
  obtain ⟨a, rfl⟩ : ∃ a, a + F.deg e n + u.shift n = b := ⟨b - u.shift n - F.deg e n, by abel⟩
  rw [z.push_apply _ (add_right_comm ..), Endo.push, Shifted.map_apply _ rfl, z.push_apply _ rfl, Endo.push, Shifted.map_apply _ rfl,
    ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1; exact LinearMap.ext ((u.u n).comm rfl rfl _)

theorem map_comm (u : W.Endo e') (I) : u.map (z.endo.map I) = z.endo.map (u.map I) := by
  simp only [Endo.map, image_image]; congr 1; exact funext (z.push_comm u)

theorem push_le (N) : z.endo.push N ≤ N := fun n _ => Submodule.map_le_iff_le_comap.2 ((N n).2 ..)

theorem map_le (I) : z.endo.map I ≤ I := (image_le _).2 fun N => I.lower (z.push_le N)

theorem scalar_excess_map_eq_comap (g I J) : exc (g + e) (z.endo.map I) J = exc g I (z.endo.comap J) :=
  tendsto_nhds_unique (l := large I ×ˢ large J) (tendsto_excess_large ((tendsto_image ..).comp tendsto_fst) tendsto_snd _) <|
    (tendsto_excess_large tendsto_fst ((tendsto_image ..).comp tendsto_snd) g).congr fun x => tendsto_nhds_unique (tendsto_excess₂ ..) <| by
      rw [Function.comp_apply, ← Endo.term_push, show F.deg g + z.endo.shift = F.deg (g + e) from funext fun n => (F.deg_add ..).symm]; exact tendsto_excess₂ ..

def mul (x : W.Scalar e') : W.Scalar (e + e') := ⟨fun n => x.1 n * z.1 n, fun n => by rw [add_comm, F.deg_add]; exact (W.Y n).all.mul (x.2 n) (z.2 n)⟩

theorem push_mul (x : W.Scalar e') (N) : (z.mul x).endo.push N = x.endo.push (z.endo.push N) := funext fun n => GradedSubmodules.ext fun b => by
  obtain ⟨a, rfl⟩ : ∃ a, a + F.deg e n + F.deg e' n = b := ⟨b - F.deg e' n - F.deg e n, by abel⟩
  rw [x.push_apply _ rfl, z.push_apply _ rfl, push_apply (a := a) _ _ (by rw [F.deg_add, add_assoc]), ← Submodule.map_comp, ← ModuleCat.hom_comp,
    ← (W.M n).act_mul _ _ (of_mem ..) (add_comm ..), ← of_mul (x.2 n) (z.2 n) ((add_comm ..).trans (F.deg_add ..).symm)]; rfl

theorem map_mul (x : W.Scalar e') (I) : (z.mul x).endo.map I = x.endo.map (z.endo.map I) := by
  simp only [Endo.map, image_image]; congr 1; exact funext (z.push_mul x)

instance instInhabited : Inhabited (W.Scalar e) := ⟨0, fun _ => zero_mem _⟩

variable (W) in
def one : W.Scalar 0 := ⟨1, fun n => (W.Y n).all.one (by simp)⟩

theorem push_one (N) : (one W).endo.push N = N := funext fun n => GradedSubmodules.ext fun a => by
  rw [push_apply (a := a) _ _ (by simp)]; simp [one, of_one]

end Scalar

theorem map_le_span (z : W.Scalar e) (I) : z.endo.map I ≤ span e I := le_iSup (fun z : W.Scalar e => z.endo.map I) z

theorem span_le (e) (I : W.Part) : span e I ≤ I := iSup_le (·.map_le I)

theorem span_mono (e) : Monotone (span (E := W) e) := fun _ _ h => iSup_mono fun z => z.endo.gc.monotone_l h

@[simp] theorem span_zero (I : W.Part) : span 0 I = I := (span_le ..).antisymm fun N m => map_le_span (.one W) I ⟨N, m, (Scalar.push_one N).ge⟩

theorem Endo.map_span (u : W.Endo e') (e I) : u.map (span e I) = span e (u.map I) := by simp only [span, u.gc.l_iSup, Scalar.map_comm _ u]

theorem span_iSup {κ : Sort*} (e) (I : κ → W.Part) : span e (⨆ k, I k) = ⨆ k, span e (I k) := 
  (iSup_congr fun z : W.Scalar e => z.endo.gc.l_iSup (f := I)).trans iSup_comm

theorem span_sup (e) (I J : W.Part) : span e (I ⊔ J) = span e I ⊔ span e J := (iSup_congr fun z : W.Scalar e => z.endo.gc.l_sup (a₁ := I) (a₂ := J)).trans iSup_sup_eq

theorem span_span (e e') (I : W.Part) : span e' (span e I) ≤ span (e + e') I := iSup_le fun x => by
  rw [span, x.endo.gc.l_iSup]; exact iSup_le fun z => z.map_mul x I ▸ map_le_span ..

theorem span_comm (e e') (I : W.Part) : span e' (span e I) = span e (span e' I) := by simp only [span.eq_1 e', span_iSup, Endo.map_span]

theorem Scalar.excess_scalar_map_le (z : W.Scalar e) (g I J) : exc (g + e) (z.endo.map I) (z.endo.map J) ≤ exc g I J :=
  (z.scalar_excess_map_eq_comap ..).trans_le (excess_mono₂ le_rfl (z.endo.gc.le_u_l J) g)

theorem Sits.span (h : Sits g I J) (e) : Sits (g + e) (span e I) (span e J) :=
  .iSup_le fun z => Sits.mono ((z.excess_scalar_map_le ..).trans h) le_rfl (map_le_span ..)

theorem exists_finite_span (g e) (I : W.Part) (p : 0 < η) : ∃ s : Finset (W.Scalar e), exc g (span e I) (s.sup (·.endo.map I)) ≤ η := exists_finsetSup g _ p

theorem exists_excess_span_le (g e) (I : W.Part) (p : 0 < η) : ∃ k : ℕ, ∀ J, exc (g + e) (span e I) (span e J) ≤ η + k * exc g I J := by
  obtain ⟨s, h⟩ := exists_finite_span (g + e) e I p
  refine ⟨s.card, fun J => (excess_triangle₃ ..).trans (add_le_add h ((excess_finsetSup_le_sum₂ ..).trans ((s.sum_le_card_nsmul _ _ fun z _ => ?_).trans_eq (nsmul_eq_mul ..))))⟩
  exact (excess_mono₂ le_rfl (map_le_span z J) _).trans (z.excess_scalar_map_le ..)

end Stage

end FormsAsCovers.Summit.Products.Lat
