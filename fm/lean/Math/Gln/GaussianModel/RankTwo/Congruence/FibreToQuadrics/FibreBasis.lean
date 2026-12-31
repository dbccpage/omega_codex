import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Lift
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

namespace RankTwoForms.Congruence.Join
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {t θ : ℝ}

theorem exists_bijective_le [Complete K] [IsRich K] {R : K.Sub (ι ⊕ ι)} (a : R.map .fst = ⊤) (b : R.map .snd = ⊤) :
    ∃ f : K.Map ι ι, Function.Bijective f ∧ f.graph ≤ R := by
  let p (x : Bool) : Mat (ι ⊕ ι) ι := x.rec .fst .snd
  have onto (x) : R.map (p x) = ⊤ := x.rec a b
  have r (x) : rk (R ⊓ ker (p x)) = rk R - Nat.card ι := by simpa [onto, eq_sub_iff_add_eq] using rk_exact (p x) R
  obtain ⟨C, -, c⟩ := (rich_top (Ω := K)).exists_common_compl (Y := fun x => R ⊓ ker (p x)) (fun _ => by simp) (by simp [r])
  have total (x) : (R ⊓ C).map (p x) = ⊤ := by
    refine top_unique ((onto x).ge.trans fun _ m => ?_)
    obtain ⟨v, m', rfl⟩ := mem_map.1 m
    obtain ⟨u, k, w, l, rfl⟩ := Lin.Sub.mem_sup.1 ((c x).sup_eq_top.ge (mem_top (x := v)))
    exact mem_map.2 ⟨w, ⟨by simpa using sub_mem m' (show u ∈ R from k.1), l⟩, by simpa using k.2⟩
  have zero (x) {v} (m : v ∈ R ⊓ C) (e : (p x).app v = 0) : v = 0 := mem_bot.1 ((c x).inf_eq_bot.le ⟨⟨m.1, by simpa⟩, m.2⟩)
  let f := Lin.Map.ofGraph _ (total false) (bot_unique fun v m => mem_bot.2 <| funext fun i => by
    simpa using congrFun (zero false (mem_comap.1 m) (by ext; simp [p])) (.inr i))
  have s : Function.Surjective f := f.surjective_iff.2 (by simpa [f, Lin.Map.range, Lin.Map.image, relImage_top] using total true)
  exact ⟨f, ⟨(f.injective_iff_surjective rfl).2 s, s⟩, by simp [f]⟩

variable [ValuedField K]

theorem exists_lift_le {Γ : K.Mod (ι ⊕ κ)} {b : K.Res.Map ι κ} (h : b.graph ≤ fib Γ) :
    ∃ a : K.Map ι κ, red a.graph = b.graph ∧ ∀ x ∈ (ball 0 : K.Mod ι), Sum.elim x (sub.onMap a x) ∈ Γ := by
  obtain ⟨X, l, e⟩ := exists_lift h
  obtain ⟨a, rfl⟩ : ∃ a : K.Map ι κ, a.graph = X := ⟨.ofGraph X (red_eq_top.1 (by simpa [e] using red.map_le X .fst))
    (red_eq_bot.1 (by simpa [e] using red.comap_le X .inr)), by simp⟩
  refine ⟨a, e, fun x m => l ⟨by simp [Hom.map_graph, Lin.Map.mem_graph], ?_⟩⟩
  rw [← ball_prod]; exact mem_prod.2 ⟨m, act_le_ball e le_rfl ((mem_act _).2 ⟨x, m, rfl⟩)⟩

theorem exists_factor {g π : K.Map ι κ} {N} (h : π.act (ball 0) ≤ g.act (ball 0) ⊔ N) (k : g.act (ball θ) ≤ N) (p : 0 ≤ θ) :
    ∃ a : K.Map ι ι, Function.Bijective a ∧ a.act (ball 0) ∈ Set.Icc (ball θ) (ball 0) ∧ ∀ M ≤ ball 0, π.act M ≤ g.act (a.act M) ⊔ N := by
  let Λ := ball 0 ⊓ g.submodulePreimage (π.act (ball 0) ⊔ N)
  have lo : ball θ ≤ Λ := le_inf (by gcongr) (act_le_iff.1 (k.trans le_sup_right))
  have hi : Λ ≤ ball 0 := inf_le_left
  obtain ⟨b, bij, e⟩ := exists_act_lat (M := Λ) (A := ⊤) (by simpa using core.mono hi) (by rw [show span Λ = ⊤ by simpa using span.mono lo])
  rw [lat_top] at e
  let Γ := (ball 0).prod (ball 0) ⊓ ((sub.onMap π).copair (-(sub.onMap g).comp (sub.onMap b))).preimage N
  have mem {y x} : Γ.Rel y x ↔ (y ∈ (ball 0 : K.Mod ι) ∧ x ∈ (ball 0 : K.Mod ι)) ∧ sub.onMap π y - sub.onMap g (sub.onMap b x) ∈ N := by
    simp [Γ, Lin.Sub.Rel, -ball_prod, sub_eq_add_neg]
  have le : Γ ≤ ball 0 := inf_le_left.trans (by simp)
  obtain ⟨c, i, l⟩ := exists_bijective_le (R := fib Γ) (by
    rw [← fib_map _ le, fib_eq_top]; intro y m
    obtain ⟨_, u, v, n, eq⟩ := Lin.Sub.mem_sup.1 (h ((mem_act _).2 ⟨y, m, rfl⟩))
    obtain ⟨x, m', rfl⟩ := (mem_act _).1 u
    obtain ⟨x, m₁, rfl⟩ := (mem_act _).1 (e.ge (show x ∈ Λ from
      ⟨m', (mem_preact _).2 (Lin.Sub.mem_sup.2 ⟨_, (mem_act _).2 ⟨y, m, rfl⟩, -v, neg_mem n, by simp [← eq]⟩)⟩))
    exact mem_map_fst.2 ⟨x, mem.2 ⟨⟨m, m₁⟩, by simpa [← eq]⟩⟩) (by
    rw [← fib_map _ le, fib_eq_top]; intro x m
    obtain ⟨_, u, v, n, eq⟩ := Lin.Sub.mem_sup.1 ((mem_preact _).1 (e.le ((mem_act _).2 ⟨x, m, rfl⟩)).2)
    obtain ⟨y, m', rfl⟩ := (mem_act _).1 u
    exact mem_map_snd.2 ⟨y, mem.2 ⟨⟨m', m⟩, by simpa [← eq]⟩⟩)
  obtain ⟨a, v, l⟩ := exists_lift_le l
  have u := (act_ball_eq_iff v).2 i.2
  have s : Function.Surjective a := a.surjective_iff.2 (by simpa using congr(span $u))
  refine ⟨b.comp a, bij.comp ⟨(a.injective_iff_surjective rfl).2 s, s⟩, by rw [act_comp, u, e]; exact ⟨lo, hi⟩, fun M le _ n => ?_⟩
  obtain ⟨y, m, rfl⟩ := (mem_act _).1 n
  rw [act_comp]
  exact Lin.Sub.mem_sup.2 ⟨_, (mem_act _).2 ⟨_, (mem_act _).2 ⟨_, (mem_act _).2 ⟨y, m, rfl⟩, rfl⟩, rfl⟩, _, (mem.1 (l y (le m))).2, by simp⟩

theorem exists_summand (X : K.Sub ι) (M : K.Mod ι) (p : 0 ≤ t) (w : lat X ≲ M := by within) :
    ∃ D ≤ X, twist t (lat D) ≤ M ∧ t * (rk X - rk D) ≤ len (lat X) M := by
  obtain ⟨D, l, e⟩ := exists_lat_le_lead t (lat X ⊓ M)
  refine ⟨D, by simpa using span.mono (l.trans inf_le_left), l.trans inf_le_right, ?_⟩
  have a := len_ball_le_lead (Y := lat X ⊓ M) (inf_le_left.trans (by simp)) p
  have b := len_triangle (lat X) (lat X ⊓ M) (ball t)
  rw [len_lat_ball _ p, len_inf] at b
  rw [← e, red.rk_eq] at a; linarith

theorem mul_rankModulo_fib_le_len (M : K.Mod ι) (C : K.Sub ι) (p : 0 < t) (l : M ≤ ball 0) : t * exc (fib M) (red C) ≤ len M (sub C ⊔ ball t) := by
  obtain ⟨X, le, e⟩ := exists_lat_le M
  rw [← e, ← le_div_iff₀' p]
  grw [red_le_excMod X C p, excMod]; gcongr

theorem exists_basis (g : K.Map ι κ) (Φ : K.Map κ κ) {Z : K.Sub κ} {b : K.Res.Map ι κ} (range : b.range ≤ red Z) {Y Rel : K.Mod κ}
    (gY : g.act (ball 0) ≤ Y) (rY : Rel ≤ Y) (w : Y ≲ Φ.act (ball 0)) (p : 0 ≤ t) (lt : t < θ) :
    ∃ (a : K.Map ι ι) (D : K.Sub ι), Function.Bijective a ∧ a.act (ball 0) ∈ Set.Icc (ball θ) (ball 0) ∧
      t * (Nat.card ι - rk D) ≤ len (Φ.act (lat Z)) (g.act (ball 0) ⊔ (Rel ⊔ twist θ Y) ⊔ twist θ (Φ.act (ball 0))) ∧
      ∀ J ≤ D, ∀ B C, g.image B ≤ C → (θ - t) * exc (b.image (red J)) (red (Φ.preimage C)) ≤
        len (lat (a.image J)) (sub B ⊔ ball θ) + len Rel (twist θ Y ⊔ sub C) + len Y (Φ.act (ball 0) ⊔ sub C) := by
  obtain ⟨π, v, l⟩ := exists_lift_le (Γ := (lat ⊤).prod (lat Z)) (b := b) (by
    rw [← lat_prod, fib_lat, Lax.map_prod]; intro x m
    exact mem_prod.2 ⟨by simp, range (Lin.Map.mem_image.2 ⟨_, mem_top, Lin.Map.mem_graph.1 m⟩)⟩)
  replace l : π.act (ball 0) ≤ lat Z := act_le_iff.2 fun x m => (mem_preact _).2 (mem_prod.1 (l x m)).2
  have zM : Φ.act (lat Z) ≤ Φ.act (ball 0) := act_mono _ (by simp)
  have tM (s) : Φ.act (ball s) = twist s (Φ.act (ball 0)) := act_ball ..
  generalize Φ.act (ball 0) = M at *
  obtain ⟨N, hN⟩ : ∃ N, N = Rel ⊔ twist θ Y ⊔ twist θ M := ⟨_, rfl⟩
  have MN : M ≲ N := by rw [hN]; within
  have πZ := act_mono Φ l
  have dom : lat ⊤ ≲ (Φ.comp π).submodulePreimage (g.act (ball 0) ⊔ N) := by
    obtain ⟨s, h⟩ : Φ.act (π.act (ball 0)) ≲ g.act (ball 0) ⊔ N := by within
    exact ⟨s, act_le_iff.1 (by rwa [act_twist, lat_top, act_comp])⟩
  obtain ⟨D, -, d, r⟩ := exists_summand ⊤ _ p dom
  obtain ⟨e, -, fix, onto⟩ := exists_proj_act (ball 0) D
  obtain ⟨a, bij, near, h⟩ := exists_factor (g := g) (π := (Φ.comp π).comp ((scalarMap t).comp e)) (N := N) (θ := θ)
    (by rw [act_comp, act_le_iff, act_comp, act_scalarMap, onto, inf_comm]; exact d)
    (by rw [act_ball, hN]; grw [gY]; exact le_sup_right.trans le_sup_left) (by linarith)
  refine ⟨a, D, bij, near, ?_, fun J le B C im => ?_⟩
  · rw [sup_assoc, ← hN, ← rk_top (L := K)]
    grw [r, ← len_mono_left πZ (g.act (ball 0) ⊔ N), ← act_comp, ← len_inf (Lin.Map.act _ _), ← act_inf_preact, len_act_act _ _ _ (by rw [lat_top] at dom; within), lat_top]
    refine len_mono_right _ (sup_le inf_le_right ?_) (by rw [lat_top] at dom; within)
    rw [Lin.Map.ker, ← preact_sub]; gcongr; simp
  have eJ : e.act (lat J) = lat J := by
    rw [act_congr (b := 1) fun x m => by simp [fix x (le (by simpa using m))], act_one]
  have aJ : a.act (lat J) ≤ lat (a.image J) := le_lat_iff.2 ⟨by simp, (act_mono _ (by simp)).trans near.2⟩
  have h := (h (lat J) (by simp)).trans (sup_le_sup_right (act_mono g aJ) N)
  simp only [act_comp, act_scalarMap, eJ, act_twist] at h
  have πJ : π.act (lat J) ≤ ball 0 := act_le_ball v (by simp)
  have JM : Φ.act (π.act (lat J)) ≤ M := (act_mono _ (act_mono _ (by simp))).trans (πZ.trans zM)
  have gJ : g.act (lat (a.image J)) ≤ g.act (ball 0) := act_mono _ (by simp)
  have gB : g.act (sub B ⊔ ball θ) ≤ twist θ Y ⊔ sub C := by rw [act_sup, act_sub, act_ball, sup_comm]; gcongr
  have gθ : g.act (lat (a.image J)) ≲ g.act (sub B ⊔ ball θ) := Within.act (by within) g
  have ker : sub Φ.ker ≤ sub (Φ.preimage C) ⊔ ball (θ - t) := le_sup_of_le_left (by rw [Lin.Map.ker]; gcongr; simp)
  calc _ ≤ len (π.act (lat J)) (sub (Φ.preimage C) ⊔ ball (θ - t)) := by
        rw [← fib_lat, ← fib_act v (by simp)]; exact mul_rankModulo_fib_le_len _ _ (by linarith) πJ
    _ = len (Φ.act (π.act (lat J))) (twist (θ - t) M ⊔ sub C) := by
        have s (X) : Φ.act X ≤ sub Φ.range := span_le_iff.1 (by rw [span_act]; exact Φ.image_mono le_top)
        rw [← sup_eq_left.2 ker, ← len_act_act Φ (π.act (lat J)) (sub (Φ.preimage C) ⊔ ball (θ - t)), act_sup, act_sub, Φ.image_preimage, Hom.map_inf, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ (s _),
          len_inf_of_le (s _), tM]
    _ = len (twist t (Φ.act (π.act (lat J)))) (twist θ M ⊔ sub C) := by rw [← len_twist t (Φ.act (π.act (lat J))) (twist (θ - t) M ⊔ sub C)]; simp [twist_twist]
    _ ≤ len (g.act (lat (a.image J)) ⊔ Rel ⊔ twist θ Y) (twist θ M ⊔ sub C) := by
        rw [← len_sup_of_le (Y := _ ⊔ _) le_sup_left]
        exact len_mono_left (by simpa only [hN, sup_assoc] using h) _
    _ ≤ _ := by
        grw [len_triangle _ (twist θ Y ⊔ sub C) (twist θ M ⊔ sub C), len_sup_of_le le_sup_left, len_sup_le (g.act (lat (a.image J))) Rel (twist θ Y ⊔ sub C),
          len_mono_right _ gB gθ, len_act_le g (lat (a.image J)) (sub B ⊔ ball θ), len_sup_of_le le_sup_right]
        rw [← len_twist θ Y (M ⊔ sub C)]; simp

end RankTwoForms.Congruence.Join
