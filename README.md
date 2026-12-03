# Teknoloji Emeği Radarı

Dünyada teknoloji ve oyun sektöründe örgütlenme, sendika, grev, işten çıkarma ve işçi hakları haberlerini tek bir sayfada toplayan, kendi kendine güncellenen bir haber sitesi. Haberler birçok kaynağın RSS beslemesinden her 3 saatte bir otomatik olarak çekilir.

## Nerede?

- **Site:** `https://<kullanıcı-adı>.github.io/teknoloji-emegi-radari/`
- **Birleşik RSS beslemesi:** `https://<kullanıcı-adı>.github.io/teknoloji-emegi-radari/feed.xml`
- **Kaynak listesi (OPML):** `https://<kullanıcı-adı>.github.io/teknoloji-emegi-radari/feeds.opml`

`<kullanıcı-adı>` yerine GitHub kullanıcı adınızı yazın.

## İlk kurulum (bir kez)

Dosyaları GitHub'a yükledikten sonra depoda **Settings → Pages** bölümüne gidin ve **Source** olarak **GitHub Actions**'ı seçin. Birkaç dakika içinde site yayına girer.

## Yeni kaynak nasıl eklenir?

1. GitHub'da depodaki `feeds.yaml` dosyasını açın.
2. Sağ üstteki **kalem simgesine** (✏️ Edit) tıklayın.
3. Var olan 3 satırlık bir bloğu kopyalayıp listenin sonuna yapıştırın. Örneğin:

   ```yaml
     - name: "Kaynağın adı"
       url: "https://ornek.com/feed/"
       category: "Sendikalar"
   ```

4. `name` (görünecek ad), `url` (RSS adresi) ve `category` (`Haber taraması`, `Sendikalar` veya `Analiz`) değerlerini değiştirin. Başlardaki boşlukları aynen koruyun.
5. **Commit changes** düğmesine tıklayın.
6. Birkaç dakika bekleyin; site kendiliğinden yeniden oluşturulur.

Bir kaynak çalışmazsa site bozulmaz; o kaynak sayfanın en altındaki **Kaynak durumu** bölümünde listelenir.
