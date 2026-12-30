import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift

noncomputable section
namespace RankTwoForms.ValuedField
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {W X Y Z : K.Mod ι} {s t : ℝ}

def gens (Y Z : K.Mod ι) : ℝ := limUnder (𝓝[>] 0) fun t => len Y (Z ⊔ twist t Y) / t

theorem len_inf_sup_twist (Y Z : K.Mod ι) (h : 0 ≤ t) : len Y (Z ⊓ Y ⊔ twist t Y) = len Y (Z ⊔ twist t Y) := by
  rw [sup_comm, ← sup_inf_assoc_of_le Z (twist_le Y h), len_inf', sup_comm]

theorem len_sup_sup_twist (Y Z : K.Mod ι) (h : 0 ≤ t) : len (Y ⊔ Z) (Z ⊔ twist t (Y ⊔ Z)) = len Y (Z ⊔ twist t Y) := by
  have := twist_le Z h
  rw [len_sup_of_le le_sup_left, Hom.map_sup]; congr 1; order

theorem len_map_sup_twist (f : Mat ι κ) (Y : K.Mod ι) (Z : K.Mod κ) (t : ℝ) :
    len (Y.map f) (Z ⊔ twist t (Y.map f)) = len Y (Z.comap f ⊔ twist t Y) := by
  rw [len_map f Y (Z ⊔ twist t (Y.map f)), Hom.map_map]; congr 1
  refine le_antisymm (fun x m => ?_) (sup_le (Lin.Sub.comap_mono f le_sup_left) (map_le_iff.1 le_sup_right))
  obtain ⟨z, hz, _, ⟨y, hy, rfl⟩, e⟩ := Lin.Sub.mem_sup.1 (Lin.Sub.mem_comap.1 m)
  exact Lin.Sub.mem_sup.2 ⟨x - y, by simpa [← e], y, hy, by simp⟩

theorem len_sup_twist_add (Y Z : K.Mod ι) (h : 0 ≤ s) (h' : 0 ≤ t) :
    len Y (Z ⊔ twist (t + s) Y) = len Y (Z ⊔ twist s Y) + len (twist s Y) (Z ⊔ twist (t + s) Y) := by
  have : twist (t + s) Y ≤ twist s Y := by gcongr; simpa
  rw [len_eq_of_le_left (twist_le Y h) (Z ⊔ twist (t + s) Y)]; congr 2; order

theorem len_relImage_sup_twist {R : K.Sub (κ ⊕ ι)} (e : (sub R).relImage (ball 0) = Y) (Z : K.Mod ι) (h : 0 ≤ t) :
    len Y (Z ⊔ twist t Y) = t * rk (R.map .fst) - len ((sub R).relPreimage Z ⊓ ball 0) (ball t) := by
  obtain ⟨G, hG⟩ : ∃ G : K.Mod (κ ⊕ ι), G = (ball 0).comap .fst ⊓ sub R := ⟨_, rfl⟩
  obtain rfl : G.map .snd = Y := hG ▸ e
  have a : .ker .fst ⊓ G = sub (R ⊓ .ker .fst) := by ext; simp +contextual [hG, zero_mem, and_comm]
  have a : .ker .fst ⊓ G ≤ twist t G := by rw [a, sub_le_twist, ← a]; exact inf_le_right
  have b : G.map .fst = lat (R.map .fst) := by simp [hG, lat, inf_comm _ (sub R), Lin.Sub.map_inf_comap]
  have c : (Z.comap .snd ⊓ G).map .fst = (sub R).relPreimage Z ⊓ ball 0 := by rw [hG, inf_comm _ (sub R), ← inf_assoc, Lin.Sub.map_inf_comap]; rfl
  have l : (sub R).relPreimage Z ⊓ ball 0 ≤ lat (R.map .fst) := b ▸ c ▸ Lin.Sub.map_mono _ inf_le_right
  have k := len_eq_of_le_left l (twist t (lat (R.map .fst)))
  rw [len_twist_self (lat (R.map .fst)) h, span_lat] at k
  rw [k, ← len_inf_of_le l (Z := ball t), inf_comm (ball t), lat_inf_ball _ h, add_sub_cancel_right, ← b, ← c, len_map_sup_twist, len_map_sup_twist,
    Lin.Sub.comap_map, ← len_inf_sup_twist _ _ h, sup_right_comm, ← len_inf' G (_ ⊔ Lin.Sub.ker _),
    sup_inf_assoc_of_le _ (sup_le inf_le_right (twist_le G h)), sup_eq_left.2 (le_sup_of_le_right a)]

private theorem tendsto_aux {R : K.Sub (κ ⊕ ι)} (e : (sub R).relImage (ball 0) = Y) (Z : K.Mod ι) :
    Tendsto (fun t => len (twist s Y) (Z ⊔ twist t (twist s Y)) / t) (𝓝[>] 0) (𝓝 (rk (R.map .fst) - rk (lead s ((sub R).relPreimage Z)))) := by
  have := (tendsto_len_div (inf_le_right (a := twist (-s) ((sub R).relPreimage Z)))).const_sub (rk (R.map .fst))
  rw [fib_inf_ball] at this
  refine this.congr' (eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => ?_)
  dsimp only
  rw [len_twist_left s Y (Z ⊔ twist t (twist s Y)), Hom.map_sup, twist_comm t, twist_twist (-s), neg_add_cancel, twist_zero,
    len_relImage_sup_twist e _ p.le]
  simp [sub_div, p.ne']

theorem gens_relImage {R : K.Sub (κ ⊕ ι)} (e : (sub R).relImage (ball 0) = Y) (Z : K.Mod ι) (s : ℝ) :
    gens (twist s Y) Z = rk (R.map .fst) - rk (lead s ((sub R).relPreimage Z)) := (tendsto_aux e Z).limUnder_eq

theorem tendsto_gens (Y Z : K.Mod ι) : Tendsto (fun t => len Y (Z ⊔ twist t Y) / t) (𝓝[>] 0) (𝓝 (gens Y Z)) :=
  let ⟨_, e⟩ := exists_image Y; tendsto_nhds_limUnder ⟨_, by simpa only [twist_zero] using tendsto_aux e Z (s := 0)⟩

theorem antitone_gens (Y Z : K.Mod ι) : Antitone fun t => gens (twist t Y) Z := fun s t h => by
  obtain ⟨R, e⟩ := exists_image Y
  simp only [gens_relImage e]; gcongr

theorem len_sup_twist_eq_integral (Y Z : K.Mod ι) (h : 0 ≤ t) : len Y (Z ⊔ twist t Y) = ∫ s in 0..t, gens (twist s Y) Z := by
  obtain ⟨R, e⟩ := exists_image Y
  simp [gens_relImage e, len_relImage_sup_twist e Z h, len_inf_ball_eq_integral _ h, intervalIntegrable_rk_lead]

theorem len_eq_integral_gens (h : 0 ≤ t) (l : twist t Y ≤ Z) : len Y Z = ∫ s in 0..t, gens (twist s Y) Z := by
  simpa [l] using len_sup_twist_eq_integral Y Z h

theorem len_sup_twist_le (Y Z : K.Mod ι) (h : 0 ≤ t) : len Y (Z ⊔ twist t Y) ≤ t * gens Y Z := by
  simpa [len_sup_twist_eq_integral Y Z h] using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h
    (antitone_gens Y Z).intervalIntegrable intervalIntegrable_const fun _ m => antitone_gens Y Z m.1

theorem le_len_sup_twist (Y Z : K.Mod ι) (h : 0 ≤ t) : t * gens (twist t Y) Z ≤ len Y (Z ⊔ twist t Y) := by
  simpa [len_sup_twist_eq_integral Y Z h] using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) h
    intervalIntegrable_const (antitone_gens Y Z).intervalIntegrable fun _ m => antitone_gens Y Z m.2

theorem len_le_mul_gens (h : 0 ≤ t) (l : twist t Y ≤ Z) : len Y Z ≤ t * gens Y Z := by simpa [l] using len_sup_twist_le Y Z h

theorem mul_gens_le_len (Y Z : K.Mod ι) (h : 0 ≤ t) (w : Y ≲ Z := by within) : t * gens (twist t Y) Z ≤ len Y Z :=
  (le_len_sup_twist Y Z h).trans (len_mono_right Y le_sup_left w)

theorem concaveOn_len_sup_twist (Y Z : K.Mod ι) : ConcaveOn ℝ (.Ici 0) fun t => len Y (Z ⊔ twist t Y) := by
  obtain ⟨R, e⟩ := exists_image Y
  refine (((concaveOn_id (convex_Ici (0 : ℝ))).smul (rk_nonneg (R.map .fst))).sub
    ((convexOn_len_ball ((sub R).relPreimage Z ⊓ ball 0)).subset (Set.subset_univ _) (convex_Ici 0))).congr fun t h => ?_
  simp [len_relImage_sup_twist e Z h, mul_comm]

theorem len_sup_twist_div_anti (Y Z : K.Mod ι) (h : 0 < s) (l : s ≤ t) : len Y (Z ⊔ twist t Y) / t ≤ len Y (Z ⊔ twist s Y) / s := by
  simpa [len_of_le, neg_div] using
    (concaveOn_len_sup_twist Y Z).neg.secant_mono (Set.mem_Ici.2 le_rfl) h.le (h.le.trans l) h.ne' (h.trans_le l).ne' l

theorem len_sup_twist_eq_ker (Y Z : K.Mod ι) (h : 0 ≤ t) (w : Y ≲ Z := by within) : len Y (Z ⊔ twist t Y) = len (Y ⊓ twist (-t) Z) Z := by
  rw [sup_comm]; linarith [len_eq_of_le_left (twist_le Y h) Z, len_eq_of_le_right Y (le_twist Z (neg_nonpos.2 h)), len_twist_left t Y Z]

theorem len_sup_twist_mono (l : X ≤ Y) (l' : Z ≤ W) (h : 0 ≤ t) (w : Y ≲ Z ⊔ ball 0 := by within) :
    len X (W ⊔ twist t X) ≤ len Y (Z ⊔ twist t Y) := by
  refine (len_mono_right X (sup_le_sup_right l' (twist t X))).trans (le_of_tendsto' (tendsto_len_sup_ball X (Z ⊔ twist t X)) fun s => ?_)
  refine le_trans ?_ (len_mono_right Y (sup_le_sup_right (le_sup_left (a := Z) (b := ball s)) (twist t Y)))
  have w : Y ≲ Z ⊔ ball s := by within
  rw [sup_right_comm, len_sup_twist_eq_ker _ _ h w, len_sup_twist_eq_ker _ _ h (l.trans_within w)]
  exact len_mono_left (inf_le_inf_right _ l) _ (inf_le_left.trans_within w)

theorem gens_le_of_len {U V : K.Mod κ} (h : ∀ t, 0 ≤ t → len Y (Z ⊔ twist t Y) ≤ len U (V ⊔ twist t U)) : gens Y Z ≤ gens U V :=
  le_of_tendsto_of_tendsto (tendsto_gens Y Z) (tendsto_gens U V) <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) =>
    div_le_div_of_nonneg_right (h t p.le) p.le

theorem gens_eq_of_len {U V : K.Mod κ} (h : ∀ t, 0 ≤ t → len Y (Z ⊔ twist t Y) = len U (V ⊔ twist t U)) : gens Y Z = gens U V :=
  (gens_le_of_len fun t p => (h t p).le).antisymm (gens_le_of_len fun t p => (h t p).ge)

@[simp] theorem gens_nonneg (Y Z : K.Mod ι) : 0 ≤ gens Y Z := by simpa using (len_nonneg ..).trans (len_sup_twist_le Y Z zero_le_one)

theorem gens_le_rk (Y Z : K.Mod ι) : gens Y Z ≤ rk (span Y) :=
  le_of_tendsto (tendsto_gens Y Z) <| eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => (div_le_iff₀' p).2 (len_le_mul_rk p.le le_sup_right)

theorem gens_of_le (l : Y ≤ Z) : gens Y Z = 0 := tendsto_nhds_unique (tendsto_gens Y Z) (by simp [len_of_le (le_sup_of_le_left l)])
@[simp] theorem gens_sup (Y Z : K.Mod ι) : gens (Y ⊔ Z) Z = gens Y Z := gens_eq_of_len fun _ => len_sup_sup_twist Y Z
@[simp] theorem gens_inf (Y Z : K.Mod ι) : gens Y (Y ⊓ Z) = gens Y Z := inf_comm Z Y ▸ gens_eq_of_len fun _ => len_inf_sup_twist Y Z
theorem gens_map (f : Mat ι κ) (Y : K.Mod ι) (Z : K.Mod κ) : gens (Y.map f) Z = gens Y (Z.comap f) := gens_eq_of_len fun t _ => len_map_sup_twist ..

@[simp] theorem gens_twist (s : ℝ) (Y Z : K.Mod ι) : gens (twist s Y) (twist s Z) = gens Y Z :=
  gens_eq_of_len fun t _ => by simpa [add_comm] using len_twist s Y (Z ⊔ twist t Y)

@[simp] theorem gens_move (g) (Y Z : K.Mod ι) : gens (move g Y) (move g Z) = gens Y Z :=
  gens_eq_of_len fun t _ => by rw [← move_twist, ← Hom.map_sup, len_move]

@[gcongr] theorem gens_mono (l : X ≤ Y) (l' : Z ≤ W) (w : Y ≲ Z ⊔ ball 0 := by within) : gens X W ≤ gens Y Z :=
  gens_le_of_len fun _ h => len_sup_twist_mono l l' h w

theorem le_of_gens (h : gens Y Z ≤ 0) (w : Y ≲ Z ⊔ ball 0 := by within) : Y ≤ Z := by
  have k {X : K.Mod ι} (h : gens X Z ≤ 0) : X ≤ Z ⊔ twist 1 X := le_of_len (by within) (by linarith [len_sup_twist_le X Z zero_le_one])
  obtain ⟨s, l⟩ := id w
  have a : Y ≤ Z ⊔ ball 0 := (le_sup_twist_of_le (k h) one_pos s).trans (sup_le le_sup_left l)
  have b : ball 0 ⊓ (Y ⊔ Z) ≤ Z := nakayama (k ((gens_mono (Y := Y ⊔ Z) inf_le_right (le_refl Z)).trans (by simpa))) one_pos
  exact (le_inf a (le_sup_left (b := Z))).trans (by rwa [sup_inf_assoc_of_le _ le_sup_right, sup_le_iff, and_iff_right le_rfl])

theorem gens_lat (A : K.Sub ι) (Z : K.Mod ι) : gens (lat A) Z = rk A - rk (fib (Z ⊓ sub A)) := by
  have l : Z ⊓ sub A ≤ sub A := inf_le_right
  rw [← red.rk_eq A, ← excess_of_ge₂ (fib_le_red l), ← fib_lat]
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_gens ..) (tendsto_len_sup_div (lat_le_ball A) _) (.of_forall fun t => ?_)
  dsimp only
  rw [← len_inf_of_le (lat_le_sub A), ← len_inf_of_le (lat_le_sub A) (Z := _ ⊔ ball t), sup_inf_assoc_of_le _ l, sup_comm Z,
    sup_inf_assoc_of_le _ (by simp), twist_lat, sup_comm, inf_comm (ball t)]

@[simp] theorem gens_ball (t : ℝ) (Z : K.Mod ι) : gens (ball t) Z = Nat.card ι - rk (lead t Z) := by
  rw [← gens_twist (-t)]; simpa [lead] using gens_lat ⊤ (twist (-t) Z)

theorem excess_lead_le_gens (t : ℝ) (Y Z : K.Mod ι) (w : Y ≲ Z ⊔ ball 0 := by within) : exc (lead t Y) (lead t Z) ≤ gens Y Z := by
  refine le_trans ?_ (gens_mono (inf_le_left (b := ball t)) le_rfl w)
  rw [← gens_twist (-t), ← lead_inf_ball Y le_rfl]
  have l : twist (-t) (Y ⊓ ball t) ≤ ball 0 := by simp
  exact le_of_tendsto_of_tendsto (tendsto_len_sup_div l _) (tendsto_gens ..) <| eventually_mem_nhdsWithin.mono fun s (p : 0 < s) =>
    div_le_div_of_nonneg_right (len_mono_right _ (sup_le_sup_left (by simp) _) ⟨s, le_sup_right⟩) p.le

theorem gens_sup_le (X Y Z : K.Mod ι) : gens (X ⊔ Y) Z ≤ gens X (Y ⊔ Z) + gens Y Z := by
  refine le_of_tendsto_of_tendsto (tendsto_gens ..) ((tendsto_gens ..).add (tendsto_gens ..)) (eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => ?_)
  simp only [← add_div, Hom.map_sup]
  rw [len_sup_eq X Y (Z ⊔ (twist t X ⊔ twist t Y))]
  exact div_le_div_of_nonneg_right (add_le_add (len_mono_right _ (by order) ⟨t, le_sup_right⟩) (len_mono_right _ (by order) ⟨t, le_sup_right⟩)) p.le

theorem gens_anti (Y : K.Mod ι) (l : Z ≤ W) : gens Y W ≤ gens Y Z := gens_le_of_len fun t _ => len_mono_right Y (sup_le_sup_right l _) ⟨t, le_sup_right⟩

theorem gens_triangle (X Y Z : K.Mod ι) (w : X ⊔ Y ≲ Z ⊔ ball 0 := by within) : gens X Z ≤ gens X Y + gens Y Z := by
  linarith [gens_mono le_sup_left le_rfl w, gens_sup_le X Y Z, gens_anti X (le_sup_left (a := Y) (b := Z))]

theorem gens_prod (Y Z : K.Mod ι) (U V : K.Mod κ) : gens (Y.prod U) (Z.prod V) = gens Y Z + gens U V := by
  refine tendsto_nhds_unique (tendsto_gens ..) (((tendsto_gens ..).add (tendsto_gens ..)).congr fun t => ?_)
  rw [← add_div, ← len_prod Y _ U _ ⟨t, le_sup_right⟩ ⟨t, le_sup_right⟩, Lax.map_prod]; congr 2
  refine le_antisymm (fun x m => ?_) (by unfold Lin.Sub.prod; apply sup_le <;> gcongr <;> simp)
  obtain ⟨⟨a, ha, b, hb, e⟩, c, hc, d, hd, e'⟩ := (mem_prod.1 m).imp Lin.Sub.mem_sup.1 Lin.Sub.mem_sup.1
  exact Lin.Sub.mem_sup.2 ⟨Sum.elim a c, mem_prod.2 ⟨ha, hc⟩, Sum.elim b d, mem_prod.2 ⟨hb, hd⟩, funext (Sum.rec (congrFun e) (congrFun e'))⟩

theorem exists_generators (Y Z : K.Mod ι) (w : Y ≲ ball 0 := by within) : ∃ X ≤ Y, Y ≤ Z ⊔ X ∧ rk (span X) = gens Y Z := by
  obtain ⟨R, e⟩ := exists_image Y
  have z : R.comap .inr = ⊥ := sub_le_ball_iff.1 <| sub_within_iff.1 <| LE.le.trans_within (by rw [← e, Hom.map_comap, ← relImage_bot]; gcongr; simp) w
  have d : (sub R).relPreimage Z ≤ sub (R.map .fst) := by rw [Hom.map_map, ← relPreimage_top]; gcongr; simp
  obtain ⟨C, -, c', -, u, r⟩ := rich_top.exists_compl_in (auxiliaryOperator_top (X := fib ((sub R).relPreimage Z))) (N := red (R.map .fst)) trivial
  obtain ⟨C, c, rfl⟩ := exists_red_le c'
  have k : lat (R.map .fst) ≤ (sub R).relPreimage Z ⊔ lat C := lat_le_of_fib (sup_le d (lat_le_sub_iff.2 c)) <| by
    rw [fib_sup' _ (lat_le_ball C), fib_lat, ← u]; exact sup_le_sup_right inf_le_left _
  have a : (sub R).relImage (lat C) ≤ Y := e ▸ relImage_mono le_rfl (lat_le_ball C)
  have b : Y ≤ Z ⊔ (sub R).relImage (lat C) := e ▸ fun y m => by
    obtain ⟨x, hx, r⟩ := mem_relImage.1 m
    obtain ⟨p, hp, q, hq, rfl⟩ := Lin.Sub.mem_sup.1 (k (Lin.Sub.mem_inf.2 ⟨by rw [Hom.map_map]; exact mem_map_fst.2 ⟨y, r⟩, hx⟩))
    obtain ⟨z, hz, r'⟩ := mem_relPreimage.1 hp
    exact Lin.Sub.mem_sup.2 ⟨z, hz, y - z, mem_relImage.2 ⟨q, hq, by simpa using r.sub r'⟩, by simp⟩
  refine ⟨_, a, b, le_antisymm ?_ (le_of_eq_of_le (by rw [← gens_sup, ← gens_sup (relImage ..)]; congr 1; order) (gens_le_rk _ Z))⟩
  have g := gens_relImage e Z 0
  rw [twist_zero, lead_zero, ← red.rk_eq, ← excess_of_ge₂ (fib_le_red d), ← r] at g
  simp [g, rk_relImage, z, c]

end RankTwoForms.ValuedField
