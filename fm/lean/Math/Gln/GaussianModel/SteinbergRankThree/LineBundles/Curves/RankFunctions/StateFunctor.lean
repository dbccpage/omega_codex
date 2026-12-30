import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.Realisation
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RankFunctions.ModuleRanks
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.HilbertPolynomial

noncomputable section
namespace SteinbergRankThree.Bundles.Curves
open CategoryTheory Filter NefGradedModule RegularModule
universe u v
variable {M : Weights} {R : Type u} [Ring R] {P Q : NefGradedModule M R} {a b c : M.nef} {s t : M.S} {e : ℕ}

instance [Length R] : HasSums fun P : NefGradedModule M R => P.Good := ⟨fun p q => ⟨_, isSum .., p.prod q⟩⟩

theorem NefGradedModule.IsResolution.const [Length R] (p : P.Good) {d : P ⟶ P} (z : d ≫ d = 0)
    (h : ∀ a, lenMod (LinearMap.ker (d.app a)) (LinearMap.range (d.app a)) = 0) : IsResolution (K := fun _ => P) (fun _ => d) 1 :=
  ⟨M.one_mem, fun _ => p, fun _ => z, fun _ a => by simpa [show P.act a a 1 = .id from LinearMap.ext (P.act_one a)] using h a⟩

theorem NefGradedModule.IsResolution.drop [Length R] {K : ℕ → NefGradedModule M R} {d : ∀ n, K (n + 1) ⟶ K n} (h : IsResolution d s) (n : ℕ) :
    IsResolution (K := fun m => K (n + m)) (fun m => d (n + m)) s := ⟨h.mem, fun _ => h.good _, fun _ => h.comp _, fun _ => h.kills _⟩

theorem NefGradedModule.IsResolution.shift [Length R] {K : ℕ → NefGradedModule M R} {d : ∀ n, K (n + 1) ⟶ K n} (h : IsResolution d s) (a) :
    IsResolution (K := fun n => (K n).shift a) (fun n => (d n).shift a) s :=
  ⟨h.mem, fun n => (h.good n).shift a, fun n => congr(Hom.shift $(h.comp n) a), fun n _ => h.kills n _⟩

namespace Realise

open Classical in
def times (P : NefGradedModule M R) (a b : M.nef) (s : M.S) : P.shift a ⟶ P.shift b :=
  if h : s ∈ M.sec (b - a) then ⟨fun c => P.act (a + c) (b + c) s, fun k => P.act_comm (by simpa) (by simpa) (by abel)⟩ else 0

theorem times_app (h : s ∈ M.sec (b - a)) : (times P a b s).app c = P.act (a + c) (b + c) s := by simp [times, h]

theorem times_comm (u : P ⟶ Q) (h : s ∈ M.sec (b - a)) : times P a b s ≫ u.shift b = u.shift a ≫ times Q a b s := by
  ext; simpa [times_app h] using u.comm (by simpa) _

section
variable {R' : Type v} [Ring R'] (Φ : NefGradedModule M R ⥤ ModuleCat.{v} R') [Φ.Additive]

omit [Φ.Additive] in
theorem map_map {N} (u : P ⟶ Q) (v : Q ⟶ N) (x) : (Φ.map v).hom ((Φ.map u).hom x) = (Φ.map (u ≫ v)).hom x := by simp

abbrev image (P : NefGradedModule M R) : NefGradedModule M R' where
  obj a := Φ.obj (P.shift a)
  act a b s := (Φ.map (times P a b s)).hom
  act_one a x := by simp [show times P a a 1 = 𝟙 _ by ext; simp [times_app, M.one_mem]]
  act_add {a b s t} h k x := by
    suffices times P a b (s + t) = times P a b s + times P a b t by simp [this]
    ext; simpa [times_app, h, k, add_mem h k] using P.act_add (by simpa) (by simpa) _
  act_act {a b c s t} h k x := by
    rw [map_map]; congr 3; ext
    simpa [times_app, h, k, show s * t ∈ M.sec (c - a) by simpa using M.mul_mem h k] using P.act_act (by simpa) (by simpa) _

abbrev push : NefGradedModule M R ⥤ NefGradedModule M R' where
  obj := image Φ
  map u := ⟨fun a => (Φ.map (u.shift a)).hom, fun h x => by simp only [map_map, times_comm u h]⟩
  map_id P := hom_ext fun a x => congr($(Φ.map_id (P.shift a)) x)
  map_comp u v := hom_ext fun a x => (map_map Φ (u.shift a) (v.shift a) x).symm

instance : (push Φ).Additive := ⟨fun {_ _ u v} => hom_ext fun a x => congr($(Φ.map_add (f := u.shift a) (g := v.shift a)) x)⟩

theorem supported {δ} (h : P.Supported δ) : (image Φ P).Supported δ := h.imp fun n h a b e => by
  suffices times P a b 1 = 0 by simp [this]
  unfold times; split_ifs
  · exact Hom.ext (funext fun c => h _ _ (by simpa using e))
  · rfl

end

section
variable {ι : Type} (P : ι → NefGradedModule M R)

abbrev total : NefGradedModule M R where
  obj a := ∀ i, (P i).obj a
  act a b s := .pi fun i => (P i).act a b s ∘ₗ .proj i
  act_one _ _ := by ext; simp
  act_add h k _ := funext fun i => (P i).act_add h k _
  act_act h k _ := funext fun i => (P i).act_act h k _

@[simps] def proj (i) : total P ⟶ P i := ⟨fun _ => .proj i, fun _ _ => rfl⟩

theorem sum_app {P Q : NefGradedModule M R} (S : Finset ι) (u : ι → (P ⟶ Q)) : (∑ i ∈ S, u i).app a = ∑ i ∈ S, (u i).app a :=
  map_sum (AddMonoidHom.mk' (fun u : P ⟶ Q => u.app a) fun _ _ => rfl) ..

variable [DecidableEq ι]

@[simps] def single (i) : P i ⟶ total P := ⟨fun a => .single R (fun i => (P i).obj a) i, fun {a b s} _ x => funext fun j =>
  (Pi.apply_single (fun i => (P i).act a b s) (by simp) i x j).symm⟩

variable [Fintype ι]

theorem sum_single : ∑ i, proj P i ≫ single P i = 𝟙 _ := by ext; simp [sum_app]

variable {P} in
theorem good_total [Length R] (h : ∀ i, (P i).Good) (q : Q.Good) : (total P).Good := by
  obtain ⟨Q, u, v, q, e⟩ := Finset.sum_induction (s := .univ) (fun i => proj P i ≫ single P i) (fun f => ∃ (Q : NefGradedModule M R) (u : _ ⟶ Q) (v : _), Q.Good ∧ u ≫ v = f)
    (by rintro _ _ ⟨Q, u, v, q, rfl⟩ ⟨N, u', v', n, rfl⟩
        exact ⟨_, u ≫ Q.inl N + u' ≫ Q.inr N, Q.fst N ≫ v + Q.snd N ≫ v', q.prod n, by ext; simp⟩)
    ⟨Q, 0, 0, q, by simp⟩ fun i _ => ⟨_, _, _, h i, rfl⟩
  exact q.of_retract u v (e.trans (sum_single P))

theorem bijective_total {R' : Type v} [Ring R'] (Φ : NefGradedModule M R ⥤ ModuleCat.{v} R') [Φ.Additive] :
    Function.Bijective (LinearMap.pi fun i => (Φ.map (proj P i)).hom) := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => ∑ i, Φ.map (single P i) (x i), fun x => ?_, fun x => funext fun i => ?_⟩
  · simpa using congr(Φ.map $(sum_single P) x)
  simp only [LinearMap.pi_apply, map_sum, Finset.sum_apply, map_map]
  rw [Fintype.sum_eq_single i fun j n => by simp [show single P j ≫ proj P i = 0 by ext; simp [n]]]
  simp [show single P i ≫ proj P i = 𝟙 _ by ext; simp]

end

variable [Length R] {ρ : State M R e} (m : ρ.toRank.Model)

theorem rk_map_corner {R' : Type v} [Ring R'] [Length R'] (σ : Rank fun P : NefGradedModule M R' => P.Good) (F : NefGradedModule M R ⥤ NefGradedModule M R') [F.Additive]
    (h : ∀ {P}, P.Good → (F.obj P).Good) {P' Q' : NefGradedModule M R} (p : P.Good) (p' : P'.Good) (q : Q.Good) (q' : Q'.Good) {a : P ⟶ Q} {b} {u : P' ⟶ Q'} :
    σ.rk (F.map (corner a b u)) ≤ σ.rk (corner (F.map a) (F.map b) (F.map u)) :=
  σ.le_of_eq (h (p.prod p')) (h (q.prod q')) ((h p).prod (h p')) ((h q).prod (h q')) (F.map (fst _ _) ≫ inl _ _ + F.map (snd _ _) ≫ inr _ _)
    (fst _ _ ≫ F.map (inl _ _) + snd _ _ ≫ F.map (inr _ _)) (by rw [corner_eq a]; ext; simp)

theorem len_top (p : P.Good) : len (⊤ : Submodule m.R (m.Φ.obj P)) = .ofReal (ρ.size P) := by simpa [Rank.size] using m.len_range p p (𝟙 P)

theorem hilbert_eq (p : P.Good) (a) : (image m.Φ P).hilbert a = ρ.size (P.shift a) :=
  (congrArg _ (len_top m (p.shift a))).trans (ENNReal.toReal_ofReal (ρ.size_nonneg (p.shift a)))

theorem kills {K : ℕ → NefGradedModule M R} {d : ∀ n, K (n + 1) ⟶ K n} (h : IsResolution d s) :
    (LinearMap.ker (m.Φ.map (d 0)).hom).map (m.Φ.map ((K 1).scalar (M.pow_mem h.mem e))).hom ⊑ LinearMap.range (m.Φ.map (d 1)).hom := by
  have g := h.good
  have k := (ENNReal.ofReal_le_ofReal (ρ.kills h)).trans ENNReal.ofReal_add_le
  rw [← m.len_range ((g _).prod (g _)) ((g _).prod (g _)), len_corner, m.len_range (g _) (g _), m.len_range (g _) (g _)] at k
  exact le_zero_iff.1 (ENNReal.le_of_add_le_add_left (by simp) (k.trans (add_zero _).ge))

theorem regular (p : P.Good) : (image m.Φ P).Regular := .of_tower fun {n w s} h => by
  have t (c) : IsTower (w · + c) s := by obtain ⟨a, μ, k, rfl⟩ := h; exact ⟨a + c, μ, k, funext fun _ => add_right_comm ..⟩
  let K I := P.shift (w I)
  let d : total K ⟶ total K := ⟨fun c => kos P (w · + c) s, fun {a b r} k x => funext fun I => by
    change kos P (w · + b) s _ I = P.act _ _ r (kos P (w · + a) s x I)
    simp only [kos_apply, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun i m => congrArg _ (P.act_comm ((t a).fits m) (by simpa) (by abel) _)⟩
  have x := kills m (.const (good_total (fun _ => p.shift _) p) (d := d) (hom_ext fun c => Fits.kos_kos (t c).fits) fun c => p.regular.tower (t c))
  rw [show (total K).scalar _ = 𝟙 _ by ext; simp, m.Φ.map_id] at x
  have b := bijective_total K m.Φ
  refine acyclic_bot.1 <| (acyclic_comap (d := (m.Φ.map d).hom) ?_ (almost_of_le (LinearMap.range_eq_top.2 b.2).ge)).1 ?_
  · refine LinearMap.ext fun x => funext fun I => ?_
    have : d ≫ proj K I = ∑ i ∈ I, sign I i • (proj K (I.erase i) ≫ times P _ _ (s i)) := hom_ext fun c x => by
      rw [sum_app, LinearMap.sum_apply]
      refine (kos_apply ..).trans (Finset.sum_congr rfl fun i m => ?_)
      change _ = sign I i • (times P _ _ (s i)).app c _
      rw [times_app (h.fits m)]; rfl
    simpa [kos_apply (P := image m.Φ P)] using congr(m.Φ.map $this x)
  · simpa [LinearMap.ker_eq_bot.2 b.1, acyclic_bot] using x

theorem good (p : P.Good) : (image m.Φ P).Good where
  regular := regular m p
  finite a := (len_top m (p.shift a)).trans_ne ENNReal.ofReal_ne_top
  torsion := supported _ p.torsion
  grows {c} h a μ k := by
    classical
    obtain ⟨C, W, l⟩ := ρ.size_le
    obtain ⟨D, g⟩ := p.grows h (a + ∑ w ∈ W, w) μ k
    choose E z using fun w => p.regular.length_le (∑ v ∈ W.erase w, v)
    refine ⟨|C| * (∑ w ∈ W, E w : ℕ) * D, g.mono fun k g => (len_top m (p.shift _)).trans_le ?_⟩
    grw [Rank.size, l _ (p.shift _), le_abs_self C, mul_assoc, mul_assoc, ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ← g, ENNReal.ofReal_sum_of_nonneg (by simp), ENNReal.ofReal_natCast, Nat.cast_sum, Finset.sum_mul]
    gcongr with w i
    refine ENNReal.ofReal_toReal_le.trans ((z w (a + k • μ + w)).trans_eq ?_)
    rw [← W.add_sum_erase _ i]; congr 2; abel

theorem resolution {K : ℕ → NefGradedModule M R} {d : ∀ n, K (n + 1) ⟶ K n} (h : IsResolution d s) :
    IsResolution (K := fun n => image m.Φ (K n)) (fun n => (push m.Φ).map (d n)) (s ^ e) where
  mem := M.pow_mem h.mem e
  good n := good m (h.good n)
  comp n := ((push m.Φ).map_comp ..).symm.trans (by rw [h.comp, Functor.map_zero])
  kills n a := by
    have : times (K (n + 1)) a a (s ^ e) = scalar _ (M.pow_mem h.mem e) := by ext; simp [times_app, M.pow_mem h.mem e]
    simp only [this]; exact kills m ((h.drop n).shift a)

def pull {e'} (σ : State M m.R e') : State M R (e' * e) where
  toRank := σ.comap (push m.Φ) (good m)
  kills {K d s} h := by
    have g := h.good
    have g' (n) := good m (g n)
    refine (rk_map_corner σ.toRank _ (good m) (g _) (g _) (g _) (g _)).trans (le_of_eq_of_le ?_ (σ.kills (resolution m h)))
    congr 2; refine Hom.ext (funext fun a => ?_)
    change (m.Φ.map _).hom = (m.Φ.map _).hom
    congr 2; ext; simp [← pow_mul', times_app, M.pow_mem h.mem]
  size_le := by
    classical
    obtain ⟨C, W, h⟩ := ρ.size_le
    obtain ⟨C', W', k⟩ := σ.size_le
    refine ⟨|C'| * (W'.card * |C|), W'.biUnion fun a => W.image (a + ·), fun P p => ?_⟩
    refine ((congrArg σ.rk ((push m.Φ).map_id P)).trans_le (k _ (good m p))).trans ?_
    rw [mul_assoc, mul_assoc, ← nsmul_eq_mul]
    refine mul_le_mul (le_abs_self _) (Finset.sum_le_card_nsmul _ _ _ fun a i => ((hilbert_eq m p a).trans_le (h _ (p.shift a))).trans ?_) (by positivity) (by positivity)
    refine mul_le_mul (le_abs_self _) (.trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (W'.subset_biUnion_of_mem _ i) (by simp))) (by positivity) (by positivity)
    rw [Finset.sum_image (by simp [Set.InjOn])]; rfl

end Realise
end SteinbergRankThree.Bundles.Curves
