# VMPC / Raport

Polski raport o publicznych argumentach Bartosza Żółtaka dotyczących jednokierunkowości VMPC i problemu P kontra NP. Wejdź na stronę przez `index.html`. Pliki działają bez kompilacji, JavaScriptu i zewnętrznych bibliotek.

## Aktualizacja raportu pod adresem /VMPC/

W repozytorium `melun/melun.github.io` raport znajduje się w katalogu `VMPC/` na gałęzi `master`. Rozpakuj paczkę i skopiuj jej **zawartość do istniejącego katalogu `VMPC/`**. Po zapisaniu zmian wejdź na [stronę raportu](https://melun.github.io/VMPC/).

## Pierwsza publikacja w osobnym repozytorium

1. Rozpakuj paczkę strony. W swoim repozytorium umieść **zawartość folderu** z plikiem `index.html` bezpośrednio w katalogu głównym gałęzi `main`. Zachowaj podkatalogi `assets/`, `materialy/` i pusty plik `.nojekyll`. Prześlij rozpakowane pliki do repozytorium.
2. W repozytorium otwórz **Settings → Pages**. W części **Build and deployment** wybierz **Deploy from a branch**, gałąź **main**, katalog **/(root)** i kliknij **Save**.
3. Po zakończeniu publikacji otwórz adres wskazany w **Settings → Pages**. Odsyłacze względne obsługują również witrynę pod adresem z nazwą repozytorium.

Jeśli używasz folderu `docs/` w istniejącym repozytorium, umieść w nim ten sam komplet plików i wybierz **/docs** jako źródło. [Instrukcja GitHub Pages](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site)

## Zawartość

- `index.html` zawiera przegląd ustaleń i wykres dwóch modeli prawdopodobieństwa.
- `analiza.html` zawiera korektę z 30 listopada 2026 r., przykład dotyczący średniego kosztu, rachunek iloczynu i pytanie o związek zdarzenia Φ z odwracaniem VMPC.
- `wyniki.html` opisuje wyniki dla VMPC1 i zakres ich weryfikacji.
- `materialy.html` prowadzi do źródeł, kodu, danych i wskazówek do sprawdzenia wyników.
- `materialy/` zawiera publiczny zestaw plików badawczych. Nazwy kodu i oryginalne notatki techniczne zachowują język angielski. Treść raportu i przewodnik po wynikach są po polsku.
